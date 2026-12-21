-- SPDX-License-Identifier: CC-BY-4.0
import Target
import Mathlib.GroupTheory.IndexNormal
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

namespace SylowDivisorIndex

/-- The join of distinct Sylow subgroups has an index constrained by the
Sylow count inside the join. -/
theorem index_mul_count_dvd {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P R : Sylow p G) (distinct : P ≠ R) :
    let H := (P : Subgroup G) ⊔ (R : Subgroup G)
    ∃ k : ℕ, 1 < k ∧ k ≡ 1 [MOD p] ∧ k * H.index ∣ P.index := by
  let H := (P : Subgroup G) ⊔ (R : Subgroup G)
  have left : (P : Subgroup G) ≤ H := le_sup_left
  have right : (R : Subgroup G) ≤ H := le_sup_right
  have different : P.subtype left ≠ R.subtype right :=
    fun eq => distinct (Sylow.subtype_injective eq)
  let : Nontrivial (Sylow p H) := ⟨P.subtype left, R.subtype right, different⟩
  let k := Nat.card (Sylow p H)
  refine ⟨k, Finite.one_lt_card_iff_nontrivial.mpr inferInstance, card_sylow_modEq_one p H, ?_⟩
  have divides : k ∣ (P : Subgroup G).relIndex H := (P.subtype left).card_dvd_index
  exact (Nat.mul_dvd_mul_right divides H.index).trans
    ((Subgroup.relIndex_mul_index left).symm ▸ dvd_rfl)

/-- Any lower bound for the admissible divisors gives a factorial test
for generation by two distinct Sylow subgroups. -/
theorem generate_of_admissible_divisor_bound {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {p d : ℕ} [Fact p.Prime] (P R : Sylow p G) (distinct : P ≠ R)
    (positive : 0 < d) (lower : ∀ k : ℕ, 1 < k → k ≡ 1 [MOD p] → k ∣ P.index → d ≤ k)
    (factorial : ¬ Nat.card G ∣ (P.index / d).factorial) :
    (P : Subgroup G) ⊔ (R : Subgroup G) = ⊤ := by
  let H := (P : Subgroup G) ⊔ (R : Subgroup G)
  change H = ⊤
  by_contra proper
  obtain ⟨k, nontrivial, congruence, divides⟩ := index_mul_count_dvd P R distinct
  have dLe := lower k nontrivial congruence ((Nat.dvd_mul_right k H.index).trans divides)
  have indexBound : H.index ≤ P.index / d := by
    apply (Nat.le_div_iff_mul_le positive).mpr
    rw [Nat.mul_comm H.index d]
    exact (Nat.mul_le_mul_right H.index dLe).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) divides)
  have core : H.normalCore = ⊥ :=
    (Subgroup.Normal.eq_bot_or_eq_top H.normalCore).resolve_right
      (fun eq => proper (top_unique (eq ▸ H.normalCore_le)))
  have cardDivides : Nat.card G ∣ H.index.factorial := by
    simpa [core, Subgroup.index_bot] using H.index_normalCore_dvd_factorial_index
  exact factorial (cardDivides.trans (Nat.factorial_dvd_factorial indexBound))

private theorem divisors_156 :
    ((156 : ℕ).divisors.filter (fun k => 1 < k ∧ k ≡ 1 [MOD 7])) = {78} := by
  decide +kernel

/-- At order 1092 the only admissible nontrivial Sylow 7-count is 78,
giving an index bound of two for the join. -/
theorem distinct_sylow_sevens_generate_at_order_1092 {G : Type*}
    [Group G] [Finite G] [IsSimpleGroup G] (order : Nat.card G = 1092)
    (P R : Sylow 7 G) (distinct : P ≠ R) :
    (P : Subgroup G) ⊔ (R : Subgroup G) = ⊤ := by
  have sevenPrime : Nat.Prime 7 := by decide
  let : Fact (Nat.Prime 7) := ⟨sevenPrime⟩
  have cardP : Nat.card P = 7 := by
    rw [P.card_eq_multiplicity, order, show (1092 : ℕ) = 7 * 156 by decide,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      sevenPrime.factorization, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 7 ∣ 156)]
    rfl
  have indexP : P.index = 156 := by
    have product := (P : Subgroup G).card_mul_index
    rw [show Nat.card (P : Subgroup G) = 7 from cardP, order] at product
    omega
  apply generate_of_admissible_divisor_bound P R distinct (d := 78) (by decide)
  · intro k nontrivial congruence divides
    have member : k ∈ (156 : ℕ).divisors.filter (fun k => 1 < k ∧ k ≡ 1 [MOD 7]) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨indexP ▸ divides, by decide⟩,
        nontrivial, congruence⟩
    rw [divisors_156, Finset.mem_singleton] at member
    simp [member]
  · rw [order, indexP]
    decide

end SylowDivisorIndex

#print axioms SylowDivisorIndex.generate_of_admissible_divisor_bound
#print axioms SylowDivisorIndex.distinct_sylow_sevens_generate_at_order_1092
