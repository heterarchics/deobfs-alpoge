import Proofs.jacobian_criterion_height
import Proofs.valuation_ring_hom_eval
import Proofs.jacobian_integral_extension
import Proofs.subst_coeff_absval_bounds
import Proofs.mv_polynomial_l1_norm
import Proofs.poly_subst_commutes

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results (main_result_nonvanishing_degree_bound)
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results.filtration_transfer_main (subst_aeval_commute_kappa_nonzero_coefficient_bounds subst_map_algebra_map_commute jacobian_nondegeneracy_lift)
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results.valuation_evaluation_growth
  (subst_commute_algebra_map height_bound_from_vanishing_valuation_evaluation_and_growth_bounds monotone_rat)
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open diophantine_approximation_height_bounds (ht)
open Height

namespace power_series_coeff_one

attribute [-instance] HahnSeries.powerSeriesAlgebra

def powerSeries_ring_equiv_hahn_series_range (k : Type) [Field k] : PowerSeries k ≃+* (HahnSeries.ofPowerSeries ℤ k).range :=
  RingEquiv.ofBijective (HahnSeries.ofPowerSeries ℤ k).rangeRestrict
    ⟨fun _ _ h => HahnSeries.ofPowerSeries_injective (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩

def laurent_series_valuation (k : Type) [Field k] : valuation_data_diophantine_approximation_framework_2 (LaurentSeries k) k where
  A := (HahnSeries.ofPowerSeries ℤ k).range
  φ := PowerSeries.constantCoeff.comp (powerSeries_ring_equiv_hahn_series_range k).symm.toRingHom

variable {k : Type} [Field k]

theorem valuation_of_power_series_eq_const_coeff (f : PowerSeries k) :
    HahnSeries.ofPowerSeries ℤ k f ∈ (laurent_series_valuation k).A ∧
      (laurent_series_valuation k).val (HahnSeries.ofPowerSeries ℤ k f) = PowerSeries.constantCoeff f := by
  have hm : HahnSeries.ofPowerSeries ℤ k f ∈ (laurent_series_valuation k).A := ⟨f, rfl⟩
  refine ⟨hm, ?_⟩
  have he : (⟨_, hm⟩ : (laurent_series_valuation k).A) = powerSeries_ring_equiv_hahn_series_range k f := rfl
  simp only [valuation_data_diophantine_approximation_framework_2.val, hm, ↓reduceDIte]
  rw [he]
  change PowerSeries.constantCoeff ((powerSeries_ring_equiv_hahn_series_range k).symm (powerSeries_ring_equiv_hahn_series_range k f)) = _
  rw [RingEquiv.symm_apply_apply]

theorem valuation_of_algebra_map_eq_self (r : k) :
    algebraMap k (LaurentSeries k) r ∈ (laurent_series_valuation k).A ∧
      (laurent_series_valuation k).val (algebraMap k (LaurentSeries k) r) = r := by
  have h : algebraMap k (LaurentSeries k) r = HahnSeries.ofPowerSeries ℤ k (PowerSeries.C r) := by
    rw [HahnSeries.ofPowerSeries_C, HahnSeries.algebraMap_apply]
    rfl
  rw [h]
  simpa using valuation_of_power_series_eq_const_coeff (PowerSeries.C r)

theorem ring_hom_commutes_with_aeval_hahn_series_valuation_schwarz {ι R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (ψ : S →+* T) (hψ : ∀ r, ψ (algebraMap R S r) = algebraMap R T r)
    (x : ι → S) (q : MvPolynomial ι R) :
    ψ (aeval x q) = aeval (ψ ∘ x) q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [hψ]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem hahn_of_alg_map_eq_alg_map (r : k) :
    HahnSeries.ofPowerSeries ℤ k (algebraMap k (PowerSeries k) r) =
      algebraMap k (LaurentSeries k) r := by
  rw [HahnSeries.algebraMap_apply, ← HahnSeries.ofPowerSeries_C]
  rfl

theorem gap_sequence_strictly_greater {b : ℕ} {G G' : ℕ → ℕ} (h : four_distinct_indices.matrix_reduction_relation b G G') (x : ℕ) : G x + 1 ≤ G' x := by
  obtain ⟨⟨_, h_growth_axioms⟩, h_sub_ne_zero⟩ := h
  have hlt : ∀ y, y + 2 ≤ G y := fun y => by
    have h1 := h_growth_axioms y
    have h2 : b + y + 2 ≤ (b + y + 2) ^ (b + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    simp only [tower_growth_function_number_field_approximation_and_witt_vectors] at h1
    omega
  have fiber_product_construction : id ≤ G := fun y => by have := hlt y; simp only [id]; omega
  have hundred_q_pow_le : G^[2] x ≤ G^[9] x := by
    rw [show 9 = 7 + 2 from rfl, Function.iterate_add_apply]
    exact Function.id_le_iterate_of_id_le fiber_product_construction 7 _
  have h2 : G^[2] x = G (G x) := rfl
  have := hlt (G x)
  have := h_sub_ne_zero x
  omega

theorem pderiv_subst_sum_zero_outside_e {d : ℕ} {𝓛 : system_data (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k}
    {v : Matrix (Fin 𝓛.s) (Fin d) k} (boolean_component_weight : invertible_jacobian_matrix 𝓛 c a v) (c' : Fin 𝓛.s → k) :
    ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, (∑ b, c' b * v b l) * aeval a (pderiv l (subst c (𝓛.R i))) = 0 := by
  intro i hi
  have hD : ∀ l, aeval a (pderiv l (subst c (𝓛.R i))) = eval_at_derivation c a (pderiv (.inr l) (𝓛.R i)) := by
    intro l
    rw [bounded_height_framework.One.pderiv_subst_comm, subst_aeval_commute_kappa_nonzero_coefficient_bounds]
    rfl
  simp_rw [hD, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  have h := boolean_component_weight.2 b i hi
  calc ∑ l, c' b * v b l * eval_at_derivation c a (pderiv (.inr l) (𝓛.R i))
      = c' b * ∑ l, eval_at_derivation c a (pderiv (.inr l) (𝓛.R i)) * v b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = 0 := by rw [h, mul_zero]


theorem schwarz_lemma_height_bound_from_gap_and_evaluation {b : ℕ} {G G' : ℕ → ℕ} (reduce_polynomial_identity_to_S : four_distinct_indices.matrix_reduction_relation b G G')
    (h_jacobian_val_bounds : jacobian_determinant_valuation_bounds b G)
    [NumberField k] {d g : ℕ} {𝓛 : system_data (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k} (hdb : d ≤ b)
    (hsize : 𝓛.size_bound_class g) (h_jacobian_nonvanishing : full_solution_conditions 𝓛 c a) (γ : Fin d → PowerSeries k)
    (hγ : ∀ l, PowerSeries.coeff 0 (γ l) = a l)
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i ∉ Finset.univ.map 𝓛.e, aeval γ (subst c (𝓛.R i)) = 0)
    {f : MvPolynomial (Fin d) ℤ}
    (hf : main_estimates_and_descent g f) (bilinear_form_add_left_pointwise_product_bilinear_shift : aeval a f = 0) (h_aeval_ne_zero_4 : aeval γ f ≠ 0) :
    height_bound_exists_diophantine_approximation_framework_2 (G' g) (G' g * conductor_sum c) (a ∘ 𝓛.e) := by
  classical
  have : CharZero (LaurentSeries k) := charZero_of_injective_algebraMap (algebraMap k _).injective
  let : Algebra ℤ (LaurentSeries k) := Ring.toIntAlgebra _
  set ψ := HahnSeries.ofPowerSeries ℤ k with h_cod_restrict
  have hψ : ∀ r : k, ψ (algebraMap k (PowerSeries k) r) = algebraMap k (LaurentSeries k) r :=
    hahn_of_alg_map_eq_alg_map
  have h_alg_map_eq_3 : ∀ r : ℤ, ψ (algebraMap ℤ (PowerSeries k) r) = algebraMap ℤ (LaurentSeries k) r := by
    intro r
    simp
  set x' : Fin d → LaurentSeries k := ψ ∘ γ with x_prime_def
  have hx' : ∀ l, x' l ∈ (laurent_series_valuation k).A ∧ (laurent_series_valuation k).val (x' l) = a l := fun l => by
    rw [← hγ l, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact valuation_of_power_series_eq_const_coeff (γ l)
  have key : ∀ Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ,
      aeval x' (subst c Q) = aeval (Sum.elim (algebraMap k (LaurentSeries k) ∘ c) x') Q := by
    intro Q
    have h := subst_aeval_commute_kappa_nonzero_coefficient_bounds (algebraMap k (LaurentSeries k) ∘ c) x' Q
    rw [subst_map_algebra_map_commute, aeval_map_algebraMap] at h
    exact h
  have hzero' : ∀ i ∉ Finset.univ.map 𝓛.e,
      aeval (Sum.elim (algebraMap k (LaurentSeries k) ∘ c) x') (𝓛.R i) = 0 := fun i hi => by
    have h := congrArg ψ (house_zero_eq_zero_house_function_and_theta_polynomials i hi)
    rw [map_zero, ring_hom_commutes_with_aeval_hahn_series_valuation_schwarz ψ hψ] at h
    rw [← key]
    exact h
  have het : jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) x' :=
    subst_commute_algebra_map _ c 𝓛.R x'
      (jacobian_nondegeneracy_lift (laurent_series_valuation k) c 𝓛.R a x' valuation_of_algebra_map_eq_self hx' hzero' h_jacobian_nonvanishing)
  have hcard : Fintype.card (Fin d) ≤ 2 * b := by rw [Fintype.card_fin]; omega
  obtain ⟨P, hPb, hP0, laurent_bound⟩ := h_jacobian_val_bounds g k (LaurentSeries k) 𝓛.γ (Fin d) c
    (Finset.univ.map 𝓛.e) 𝓛.R (rename Sum.inr f) x' hcard hsize.2.1
    (polynomial_l1_norm_height.degree_of_rename hf Sum.inr) het
  have hy : aeval x' (subst c (rename Sum.inr f)) = ψ (aeval γ f) := by
    rw [key, aeval_rename, Sum.elim_comp_inr, ring_hom_commutes_with_aeval_hahn_series_valuation_schwarz ψ h_alg_map_eq_3]
  rw [hy] at laurent_bound
  have hyA := valuation_of_power_series_eq_const_coeff (aeval γ f)
  have hyv : (laurent_series_valuation k).val (ψ (aeval γ f)) = 0 := by
    rw [hyA.2, ring_hom_commutes_with_aeval_hahn_series_valuation_schwarz (R := ℤ) (S := PowerSeries k) (T := k)
      PowerSeries.constantCoeff (fun r => by simp)]
    have hca : PowerSeries.constantCoeff ∘ γ = a := funext fun l => by
      simp [← hγ l, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [hca]
    exact bilinear_form_add_left_pointwise_product_bilinear_shift
  have hy0 : ψ (aeval γ f) ≠ 0 := fun h0 =>
    h_aeval_ne_zero_4 (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero ψ).symm))
  have hrel := height_bound_from_vanishing_valuation_evaluation_and_growth_bounds main_result_nonvanishing_degree_bound (laurent_series_valuation k) valuation_of_algebra_map_eq_self
    𝓛.e c P hPb hP0 x' a hx' hyA.1 hy0 hyv laurent_bound
  have hS : 0 ≤ ∑ j, ht (c j) := Finset.sum_nonneg fun j _ => by
    simp only [ht]
    exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_gap_strict := gap_sequence_strictly_greater reduce_polynomial_identity_to_S g
  have hG : (G g : ℝ) + 1 ≤ G' g := by exact_mod_cast h_gap_strict
  refine monotone_rat hrel (by omega) ?_
  calc ((G g : ℝ) + 1) * (1 + ∑ j, ht (c j)) ≤ G' g * (1 + ∑ j, ht (c j)) :=
        mul_le_mul_of_nonneg_right hG (by linarith)
    _ = G' g * conductor_sum c := rfl

end power_series_coeff_one

open power_series_coeff_one in
theorem main_result_hensel_to_dichotomy : power_series_coeff_one := by
  intro h_intro_b b G G' reduce_polynomial_identity_to_S _ h_jacobian_val_bounds k _ _ d g N 𝓛 c a v ξ hdb hsize h_jacobian_nonvanishing htan hξ
  classical
  by_cases hrel : height_bound_exists_diophantine_approximation_framework_2 (G' g) (G' g * conductor_sum c) (a ∘ 𝓛.e)
  · exact Or.inl hrel
  refine Or.inr fun c' => ?_
  obtain ⟨γ, hγ, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := h_intro_b k (Fin d) (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
    (fun l => ∑ b, c' b * v b l) h_jacobian_nonvanishing (pderiv_subst_sum_zero_outside_e htan c')
  refine ⟨γ, hγ, fun i hi => ?_⟩
  by_contra kernel_nonzero
  exact hrel (schwarz_lemma_height_bound_from_gap_and_evaluation reduce_polynomial_identity_to_S h_jacobian_val_bounds hdb hsize h_jacobian_nonvanishing γ (fun l => (hγ l).1) house_zero_eq_zero_house_function_and_theta_polynomials (hξ i)
    hi kernel_nonzero)

end bounded_height_framework.field_jacobian_criterion_main
