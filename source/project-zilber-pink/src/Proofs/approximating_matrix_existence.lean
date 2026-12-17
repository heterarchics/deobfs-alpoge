module
public import Proofs.field_aut_filtration
public import Proofs.galois_valuation_product
public import Proofs.disjoint_support_weighted_sum

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sequential_box_construction {g : Parameters} {Lp : ℕ} (t : flat_sequence g Lp) (σ : L ≃ₐ[ℚ] L) {n iA commuting_subalgebra_def : ℕ}
    (hK : g.K ≤ 2 * Lp) (h_one_le_pow_10 : Lp ≤ iA) (is_match_at : iA ≤ commuting_subalgebra_def) (weighted_sum_bound_sieve_approximation_implications : commuting_subalgebra_def ≤ g.K)
    (house_one_le_one_house_function_and_theta_polynomials : ∀ i, iA ≤ i → i < commuting_subalgebra_def → t.amf_construction i = 1) (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i, commuting_subalgebra_def ≤ i → t.amf_construction i = 0)
    (hn : t.n ≤ n) (h1 : 1 ≤ n) :
    ∃ C : chain_of_boxes g n (t.n + 1) 1 σ (Real.exp ((Lp : ℝ) * g.η)),
      ∀ τ', (C.S (t.n + 1) τ').f = (combine_valuations σ (g.interval_indicator_function iA commuting_subalgebra_def) (t.truncated_function_extension iA) τ').f := by
  classical
  have hft : ∀ i, t.amf_construction i ≤ t.n := fun i => t.anti (Nat.zero_le i)
  have hex : ∀ r : ℕ, ∃ i, t.amf_construction i ≤ r := fun r => ⟨g.K, by rw [t.zero g.K le_rfl]; exact Nat.zero_le r⟩
  choose h hspec exists_orthogonal_nilpotent_element using fun r => (⟨Nat.find (hex r), Nat.find_spec (hex r),
    fun j hj => Nat.find_min (hex r) hj⟩ : ∃ m, t.amf_construction m ≤ r ∧ ∀ j < m, ¬ t.amf_construction j ≤ r)
  have hlt : ∀ r i, r < t.amf_construction i ↔ i < h r := by
    intro r i
    constructor
    · intro hi
      by_contra hc
      have h2 := t.anti (not_lt.mp hc)
      have h3 := hspec r
      omega
    · intro hi
      have := exists_orthogonal_nilpotent_element r i hi
      omega
  have h_l_zero_2 : ∀ r, (if r < t.n then min (h r) iA - (h r - Lp) else commuting_subalgebra_def - iA) ≤ Lp := by
    intro r
    split_ifs <;> first | omega | simp_all
  refine ⟨⟨fun r τ' => ⟨fun _ => 1,
      fun i => (if τ' = 1 then (if t.n < r then (if iA ≤ i ∧ i < commuting_subalgebra_def then 1 else 0) else 0) else 0) +
        (if τ' = σ then (if i < iA then min (t.amf_construction i) r - min (t.amf_construction (i + Lp)) r else 0) else 0),
      fun _ => le_rfl, fun _ _ => rfl⟩,
    fun r => if r < t.n then h r - Lp else iA,
    fun r => if r < t.n then min (h r) iA - (h r - Lp) else commuting_subalgebra_def - iA,
    fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r τ' i
    have a1 := hft i
    dsimp only
    split_ifs <;> first | omega | simp_all
  · intro τ' i
    dsimp only
    split_ifs <;> first | omega | simp_all
  · intro r _
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ g.h_eta_pos_3.le
    exact_mod_cast h_l_zero_2 r
  · intro r hr i
    have a1 := hft i
    have a2 := hft (i + Lp)
    have a3 := t.anti (Nat.le_add_right i Lp)
    rcases Nat.lt_or_ge r t.n with hrn | hrn
    · have almost_every : field_aut_switch (t.n + 1) 1 σ r = σ := by
        rw [field_aut_switch, if_neg (by omega)]
      rw [almost_every]
      have e1 := hlt r i
      have e2 := hlt r (i + Lp)
      dsimp only
      by_cases a : i < h r <;> by_cases b : i + Lp < h r <;>
        simp only [a, b, iff_true, iff_false, not_lt] at e1 e2 <;> split_ifs <;> first | omega | simp_all
    · have hrN : r = t.n := by omega
      subst hrN
      have almost_every : field_aut_switch (t.n + 1) 1 σ t.n = 1 := by
        rw [field_aut_switch, if_pos rfl]
      rw [almost_every]
      dsimp only
      split_ifs <;> first | omega | simp_all
  · intro r hr τ' hτ
    funext i
    have a1 := hft i
    have a2 := hft (i + Lp)
    rcases Nat.lt_or_ge r t.n with hrn | hrn
    · have almost_every : field_aut_switch (t.n + 1) 1 σ r = σ := by
        rw [field_aut_switch, if_neg (by omega)]
      rw [almost_every] at hτ
      dsimp only
      split_ifs <;> first | omega | simp_all
    · have hrN : r = t.n := by omega
      subst hrN
      have almost_every : field_aut_switch (t.n + 1) 1 σ t.n = 1 := by
        rw [field_aut_switch, if_pos rfl]
      rw [almost_every] at hτ
      dsimp only
      split_ifs <;> first | omega | simp_all
  · intro τ'
    funext i
    have a1 := hft i
    have a2 := hft (i + Lp)
    simp only [combine_valuations, Parameters.interval_indicator_function, flat_sequence.truncated_function_extension, flat_sequence.min_remainder]
    split_ifs <;> first | omega | simp_all

end additive_combinatorics_sieve.Field.field_galois_approximation
