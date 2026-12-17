module
public import Proofs.field_sieve_construction
public import Proofs.basis_evaluation_hom
public import Proofs.galois_twisted_basis_map
public import Proofs.weighted_counting_cone_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def restrict_to_automorphism {ν : Type} (β : L ≃ₐ[ℚ] L) (a : ν → ℕ → ℝ → ℝ≥0) : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => if i.2 = β then a i.1 else 0

open Classical in
def combine_valuations {g : Parameters} (σ : L ≃ₐ[ℚ] L) (A B : CoefficientData g) : (L ≃ₐ[ℚ] L) → CoefficientData g := fun τ' =>
  { φ := fun _ => 1
    f := fun i => (if τ' = 1 then A.f i else 0) + (if τ' = σ then B.f i else 0)
    phi_le_one := fun _ => le_rfl
    φ_one := fun _ _ => rfl }

namespace outer_measure_subadditivity

theorem outer_measure_subadditivity_2 {ι : Type} [Fintype ι] (A : ι → saturation_set → Prop) :
    probability_x (fun o => ∃ i, A i o) ≤ ∑ i, probability_x (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold probability_x
  rw [e]
  exact measureReal_biUnion_finset_le _ _

end outer_measure_subadditivity

namespace main_construction_data_additive_combinatorics_sieve
variable (w : main_construction_data_additive_combinatorics_sieve L)

abbrev valuation_lifting (sc : sieve_parameter_context) (q : ℕ) [NeZero q] (a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) : Type :=
  ∀ τ' : L ≃ₐ[ℚ] L, w.field_sieve_data sc τ' q (a τ')

def product_over_galois_family {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : w.valuation_lifting sc q a)
    (X : saturation_set → uniform_ball w.D q) : w.W.M.F :=
  span_of_finset_pairwise Finset.univ fun τ' => (J τ').Y X

def product_over_indexed_galois_families {σ : Type} [Fintype σ] {sc : sieve_parameter_context} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.valuation_lifting sc (q α) (a α)) (X : ∀ α, saturation_set → uniform_ball w.D (q α)) :
    w.W.M.F :=
  span_of_finset_pairwise Finset.univ fun α => w.product_over_galois_family (J α) (X α)

theorem galois_action_equivariance (τ : L ≃ₐ[ℚ] L) {q : ℕ} (X : saturation_set → uniform_ball w.D q) (o : saturation_set) :
    w.twisted_module_map τ X o = τ • w.twisted_module_map 1 X o := by
  simp only [twisted_module_map]
  rw [galois_action_commutes_with_omega w.toExt τ, galois_action_commutes_with_omega w.toExt 1, one_smul]

theorem bijectivity_of_composed_map {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (n : ℕ) :
    Function.Bijective (basis_evaluation_map (w.ext_galois_basis 1)
      (fun τ' : L ≃ₐ[ℚ] L => (w.ring_hom_map P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))) :=
  twisted_basis_map_bijective (w.good_func_indep P hP) (w.ring_hom_map P hP n) (w.ext_galois_basis 1)

theorem existence_of_modular_bound {ν : Type} [Fintype ν] [DecidableEq ν] {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (n : ℕ)
    {q : ν → ℕ} [∀ α, NeZero (q α)] (Q : ℕ) (hPQ : (P : ℕ) ^ n ≤ Q) (hQ : ∀ α, Q ≤ q α)
    (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (hX : proper_analytic_action_data fun o α => X α o) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n),
      w.evasion_condition_field_sieve_construction_2 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q) E (fun α => w.twisted_module_map 1 (X α)) := by
  classical
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n
  let mod_p_ring_hom : ν × w.D → ℕ := fun k => q k.1
  haveI : ∀ k, NeZero (mod_p_ring_hom k) := fun k => inferInstanceAs (NeZero (q k.1))
  let continuous_x : (k : ν × w.D) → saturation_set → ZMod (mod_p_ring_hom k) := fun k o => X k.1 o k.2
  let e : ((α : ν) → uniform_ball w.D (q α)) ≃ ((k : ν × w.D) → ZMod (mod_p_ring_hom k)) :=
    { toFun := fun x k => x k.1 k.2
      invFun := fun y α j => y (α, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_analytic_at_3 : proper_analytic_action_data fun o k => continuous_x k o := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.equiv_preserves_valid_config hX e
  obtain ⟨mu_transform, trunc_error_bound_2, h_trunc_error_bound⟩ := additive_combinatorics_sieve.independent_mod_reduction (σ := ν × w.D) (q := mod_p_ring_hom) (X := continuous_x) h_analytic_at_3 (m := m)
    (fun k => hPQ.trans (hQ k.1))
  let e' : ((k : ν × w.D) → ZMod m) ≃ (ν → uniform_ball w.D m) :=
    { toFun := fun y α j => y (α, j)
      invFun := fun x k => x k.1 k.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Y : saturation_set → ν → uniform_ball w.D m := fun o => e' fun k => mu_transform k o
  have hY : proper_analytic_action_data Y := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.equiv_preserves_valid_config trunc_error_bound_2 e'
  let poly_ring : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.ring_hom_map P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (basis_evaluation_map (w.ext_galois_basis 1) poly_ring) := w.bijectivity_of_composed_map hP n
  refine ⟨fun i o => basis_evaluation_map (w.ext_galois_basis 1) poly_ring (Y o i.1) i.2, ?_, fun α τ' => ?_⟩
  · convert bijective_basis_map_preserves_surjectivity (w.ext_galois_basis 1) poly_ring hb hY
  · have hrd : ∀ a, w.gamma_existence_2 P n a = w.ring_hom_map P hP n a := fun a => by rw [main_construction_data_additive_combinatorics_sieve.gamma_existence_2, dif_pos hP]; rfl
    have hsub : ∀ o, basis_evaluation_map (w.ext_galois_basis 1) poly_ring (Y o α) τ' ≠ w.gamma_existence_2 P n (τ' • w.twisted_module_map 1 (X α) o) →
        ∃ j : w.D, mu_transform (α, j) o ≠ real_span_lie m (entropy_decomposition_determinant.probabilistic_independence_bounds.inv_apply_2 (continuous_x (α, j))) o := by
      intro o ho
      by_contra hc
      push_neg at hc
      apply ho
      have y_in_orbit : Y o α = fun j => ((((X α o j).val : ℕ) : ℤ) : ZMod m) := by
        funext j
        exact hc j
      rw [y_in_orbit, hrd]
      simp only [basis_evaluation_map, poly_ring, twisted_module_map, additive_combinatorics_sieve.Field.inv_apply_2, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
        Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm τ' (((X α o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
    calc probability_x (fun o => basis_evaluation_map (w.ext_galois_basis 1) poly_ring (Y o α) τ' ≠ w.gamma_existence_2 P n (τ' • w.twisted_module_map 1 (X α) o))
        ≤ probability_x (fun o => ∃ j : w.D, mu_transform (α, j) o ≠ real_span_lie m (entropy_decomposition_determinant.probabilistic_independence_bounds.inv_apply_2 (continuous_x (α, j))) o) :=
          measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ j : w.D, probability_x (fun o => mu_transform (α, j) o ≠ real_span_lie m (entropy_decomposition_determinant.probabilistic_independence_bounds.inv_apply_2 (continuous_x (α, j))) o) :=
          outer_measure_subadditivity.outer_measure_subadditivity_2 _
      _ ≤ ∑ _j : w.D, ((m : ℕ) : ℝ) / Q := by
          refine Finset.sum_le_sum fun j _ => (h_trunc_error_bound (α, j)).trans ?_
          have h_log_height_nonneg_2 : (0 : ℝ) < Q := by
            have : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
            exact_mod_cast this.trans_le hPQ
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h_log_height_nonneg_2 (by exact_mod_cast hQ α)
      _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
