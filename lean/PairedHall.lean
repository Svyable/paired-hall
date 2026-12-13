import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic

/-!
# Finite paired Hall certificates + clone promotion gate

Label: PURE finite certificate core. Fresh implementation in this repo
(Dec 13, 2026) of the deterministic matching reduction extracted from
section 1 of Cinna Davis's written Erdős #1035 argument.
Davis's proof is a CLAIM, not ours, unrefereed, and not fully audited;
nothing here settles #1035 or constructs the pair table for the cube
host graph.

Clone promotion test (Sidon Joint 2 / EFX rounding / any clone):
a clone is a bridge, not a metaphor, exactly when its profile data
supplies lists `N`, pair weights `w`, and the banded cut bounds below;
the conclusion is then an assignment with every vertex load `≤ 1`
(`exists_assignment_load_le_one_of_pair_certificate`). If a clone
cannot supply the cut bounds, this file gives it nothing.
-/

open scoped BigOperators
open Finset

namespace PairedHall

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

/-- Roles whose whole candidate list lies inside `J`. -/
noncomputable def contained (N : A → Finset B) (J : Finset B) : Finset A :=
  open Classical in univ.filter fun a => N a ⊆ J

/-- Roles whose candidate list meets `S`. -/
noncomputable def meets (N : A → Finset B) (S : Finset B) : Finset A :=
  open Classical in univ.filter fun a => ∃ b ∈ N a, b ∈ S

omit [Fintype B] in
lemma mem_contained {N : A → Finset B} {J : Finset B} {a : A} :
    a ∈ contained N J ↔ N a ⊆ J := by
  classical
  simp [contained]

omit [Fintype B] in
lemma mem_meets {N : A → Finset B} {S : Finset B} {a : A} :
    a ∈ meets N S ↔ ∃ b ∈ N a, b ∈ S := by
  classical
  simp [meets]

lemma complement_cards (N : A → Finset B) (J : Finset B) :
    (contained N J).card + (meets N (univ \ J)).card = Fintype.card A := by
  classical
  have h : univ.filter (fun a => ¬ N a ⊆ J) = meets N (univ \ J) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_meets, mem_sdiff]
    simp [Finset.subset_iff]
  rw [← h]
  simpa [contained] using
    (Finset.card_filter_add_card_filter_not (s := (univ : Finset A))
      (fun a => N a ⊆ J))

/-- Pair mass bookkeeping: mass inside `J × J` pays for contained
roles; mass touching `S` is paid by roles meeting `S`. -/
theorem weightedCuts (N : A → Finset B) (w : A → B × B → ℝ) (m : ℝ)
    (w0 : ∀ a q, 0 ≤ w a q)
    (support : ∀ a q, w a q ≠ 0 → q.1 ∈ N a ∧ q.2 ∈ N a)
    (mass : ∀ a, m ≤ ∑ q, w a q) (mass_le : ∀ a, (∑ q, w a q) ≤ 1)
    (J S : Finset B) :
    m * ((contained N J).card : ℝ) ≤ ∑ a, ∑ q ∈ J ×ˢ J, w a q ∧
      (∑ a, ∑ q ∈ univ.filter (fun q : B × B => q.1 ∈ S ∨ q.2 ∈ S), w a q)
        ≤ ((meets N S).card : ℝ) := by
  classical
  constructor
  · calc
      _ = ∑ _a ∈ contained N J, m := by simp [mul_comm]
      _ ≤ ∑ a ∈ contained N J, ∑ q ∈ J ×ˢ J, w a q := by
        apply sum_le_sum
        intro a ha
        have haJ := mem_contained.mp ha
        have h : (∑ q ∈ J ×ˢ J, w a q) = ∑ q, w a q := by
          apply sum_subset (subset_univ _)
          intro q _ hq
          by_contra hw
          exact hq (mem_product.mpr
            ⟨haJ (support a q hw).1, haJ (support a q hw).2⟩)
        rw [h]
        exact mass a
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun a _ _ => sum_nonneg fun q _ => w0 a q)
  · let P := univ.filter (fun q : B × B => q.1 ∈ S ∨ q.2 ∈ S)
    change (∑ a ∈ univ, ∑ q ∈ P, w a q) ≤ _
    have h : (∑ a ∈ meets N S, ∑ q ∈ P, w a q)
        = ∑ a ∈ univ, ∑ q ∈ P, w a q := by
      apply sum_subset (subset_univ _)
      intro a _ ha
      apply sum_eq_zero
      intro q hq
      by_contra hw
      have hm := support a q hw
      rcases (mem_filter.mp hq).2 with hq | hq
      · exact ha (mem_meets.mpr ⟨q.1, hm.1, hq⟩)
      · exact ha (mem_meets.mpr ⟨q.2, hm.2, hq⟩)
    rw [← h]
    calc
      _ ≤ ∑ a ∈ meets N S, (1 : ℝ) := by
        apply sum_le_sum
        intro a _
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun q _ _ => w0 a q)).trans (mass_le a)
      _ = _ := by simp

/-- Banded cuts suffice: small label sets by containment, large ones
by the complement's hit count, tiny complements by one label. -/
theorem exists_injective_of_banded_cuts (N : A → Finset B)
    (balanced : Fintype.card A = Fintype.card B) (t : ℕ)
    (small : ∀ J : Finset B, 2 * J.card ≤ Fintype.card B →
      (contained N J).card ≤ J.card)
    (middle : ∀ S : Finset B, t ≤ S.card → 2 * S.card ≤ Fintype.card B →
      S.card ≤ (meets N S).card)
    (single : ∀ b : B, t ≤ (meets N {b}).card) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a, f a ∈ N a := by
  classical
  have hcut (J : Finset B) : (contained N J).card ≤ J.card := by
    by_cases hJ : 2 * J.card ≤ Fintype.card B
    · exact small J hJ
    · let S : Finset B := univ \ J
      have hsum : S.card + J.card = Fintype.card B := by
        dsimp [S]
        rw [card_sdiff_of_subset (subset_univ _), ← card_univ (α := B)]
        exact Nat.sub_add_cancel (card_le_univ J)
      have hS : S.card ≤ (meets N S).card := by
        by_cases ht : t ≤ S.card
        · exact middle S ht (by omega)
        · by_cases he : S.Nonempty
          · obtain ⟨b, hb⟩ := he
            have hi : meets N {b} ⊆ meets N S := by
              intro a ha
              obtain ⟨c, hcn, hc⟩ := mem_meets.mp ha
              have hc' : c = b := mem_singleton.mp hc
              exact mem_meets.mpr ⟨c, hcn, hc' ▸ hb⟩
            exact (Nat.le_of_lt (by omega : S.card < t)).trans
              ((single b).trans (card_le_card hi))
          · simp [Finset.not_nonempty_iff_eq_empty.mp he]
      have hc := complement_cards N J
      change (contained N J).card + (meets N S).card = Fintype.card A at hc
      omega
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp
  intro T
  apply (card_le_card (s := T) (t := contained N (T.biUnion N)) ?_).trans
    (hcut _)
  intro a ha
  exact mem_contained.mpr fun b hb => mem_biUnion.mpr ⟨a, ha, hb⟩

/-- Solver-facing form: a feasible nonnegative pair table is enough. -/
theorem exists_injective_of_pair_certificate (N : A → Finset B)
    (balanced : Fintype.card A = Fintype.card B) (t : ℕ)
    (m : ℝ) (hm : 0 < m) (w : A → B × B → ℝ)
    (w0 : ∀ a q, 0 ≤ w a q)
    (support : ∀ a q, w a q ≠ 0 → q.1 ∈ N a ∧ q.2 ∈ N a)
    (mass : ∀ a, m ≤ ∑ q, w a q) (mass_le : ∀ a, (∑ q, w a q) ≤ 1)
    (small : ∀ J : Finset B, 2 * J.card ≤ Fintype.card B →
      (∑ a, ∑ q ∈ J ×ˢ J, w a q) ≤ m * (J.card : ℝ))
    (middle : ∀ S : Finset B, t ≤ S.card → 2 * S.card ≤ Fintype.card B →
      (S.card : ℝ) ≤
        ∑ a, ∑ q ∈ univ.filter (fun q : B × B => q.1 ∈ S ∨ q.2 ∈ S), w a q)
    (single : ∀ b : B, t ≤ (meets N {b}).card) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a, f a ∈ N a := by
  apply exists_injective_of_banded_cuts N balanced t _ _ single
  · intro J hJ
    have hc := (weightedCuts N w m w0 support mass mass_le J ∅).1.trans
      (small J hJ)
    exact_mod_cast le_of_mul_le_mul_left hc hm
  · intro S ht hS
    have hc := (middle S ht hS).trans
      (weightedCuts N w m w0 support mass mass_le ∅ S).2
    exact_mod_cast hc

/-- Vertex load of an assignment: roles sent to `b`. -/
noncomputable def load (f : A → B) (b : B) : ℕ :=
  open Classical in (univ.filter fun a => f a = b).card

/-- Injectivity is exactly the load gate: every vertex load `≤ 1`. -/
omit [Fintype B] in
theorem load_le_one_of_injective {f : A → B} (hf : Function.Injective f)
    (b : B) : load f b ≤ 1 := by
  classical
  rw [load, Finset.card_le_one]
  intro a ha a' ha'
  simp only [mem_filter, mem_univ, true_and] at ha ha'
  exact hf (ha.trans ha'.symm)

/-- Clone promotion gate: pair-certificate profile data in,
assignment with all vertex loads `≤ 1` out. A proposed Sidon
Joint 2 / EFX clone must supply the hypotheses; resemblance to
the cube argument supplies none of them. -/
theorem exists_assignment_load_le_one_of_pair_certificate
    (N : A → Finset B)
    (balanced : Fintype.card A = Fintype.card B) (t : ℕ)
    (m : ℝ) (hm : 0 < m) (w : A → B × B → ℝ)
    (w0 : ∀ a q, 0 ≤ w a q)
    (support : ∀ a q, w a q ≠ 0 → q.1 ∈ N a ∧ q.2 ∈ N a)
    (mass : ∀ a, m ≤ ∑ q, w a q) (mass_le : ∀ a, (∑ q, w a q) ≤ 1)
    (small : ∀ J : Finset B, 2 * J.card ≤ Fintype.card B →
      (∑ a, ∑ q ∈ J ×ˢ J, w a q) ≤ m * (J.card : ℝ))
    (middle : ∀ S : Finset B, t ≤ S.card → 2 * S.card ≤ Fintype.card B →
      (S.card : ℝ) ≤
        ∑ a, ∑ q ∈ univ.filter (fun q : B × B => q.1 ∈ S ∨ q.2 ∈ S), w a q)
    (single : ∀ b : B, t ≤ (meets N {b}).card) :
    ∃ f : A → B, (∀ a, f a ∈ N a) ∧ ∀ b, load f b ≤ 1 := by
  obtain ⟨f, hf, hmem⟩ :=
    exists_injective_of_pair_certificate N balanced t m hm w w0 support
      mass mass_le small middle single
  exact ⟨f, hmem, fun b => load_le_one_of_injective hf b⟩

#print axioms PairedHall.exists_injective_of_pair_certificate
#print axioms PairedHall.exists_assignment_load_le_one_of_pair_certificate
#print axioms PairedHall.weightedCuts
#print axioms PairedHall.exists_injective_of_banded_cuts
#print axioms PairedHall.load_le_one_of_injective

end PairedHall
