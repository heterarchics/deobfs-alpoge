import Proofs.matrix_aeval_root_stability
import Proofs.bounded_field_degree_2
import Proofs.galois_descent_valuation_3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
open Matrix Polynomial data_bundle_almost_complex_lattice_automorphic
open frobenius_lift_framework (rule_entry map_int_to_rat Eqv OpSubgroupStructure dvd_map)
theorem conditional_root_extraction_property : conditional_main_theorem_galois_descent_and_valuation_bounds := by
  intro h_eigen_cond h_unit_product jet_extension_exists D r₀ height_zero_real
  obtain ⟨combined_param, h_combined_param, hA⟩ := h_unit_product D.n
  choose c_k_in_T majorant_bound_xkt unit_product_ex h_case using fun q : Nat.Primes => (jet_extension_exists D.n q.1).ex
  have shift_le_cost_structure : ∀ q : ℕ, fast_growing_bounds_algebraic.Y.shift_le_x ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds D.n).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds q)) (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds (if h : q.Prime then c_k_in_T ⟨q, h⟩ else 1)) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2) := fun q => by
    split_ifs with h
    exacts [majorant_bound_xkt ⟨q, h⟩, inferInstance]
  let T := ∏ q ∈ Finset.range (r₀ + 1), (if h : q.Prime then c_k_in_T ⟨q, h⟩ else 1)
  have spec_condition_a : 0 < T := Finset.prod_pos fun q _ => by
    by_cases h : q.Prime
    · rw [dif_pos h]; exact unit_product_ex _
    · rw [dif_neg h]; exact one_pos
  have subsequence_convergence : ∀ q : Nat.Primes, q.1 ∣ r₀ → c_k_in_T q ∣ T := fun q hq => by
    have := Finset.dvd_prod_of_mem (fun q => if h : q.Prime then c_k_in_T ⟨q, h⟩ else 1)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd height_zero_real hq)))
    rwa [dif_pos q.2] at this
  refine ⟨combined_param * T, mul_pos h_combined_param spec_condition_a, fun p _ x 𝔱 δ' g f f_i_nonzero max_bound_bounded_arithmetic_instances_3_2 it _ _ hg => ?_⟩
  have e : ∀ a, map_to_real_x δ' *ᵥ int_to_rat_coe a = int_to_rat_coe (δ' *ᵥ a) := fun a =>
    funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) δ' a i).symm
  have fx : map_to_real_x δ' *ᵥ x = x := by
    have : Submodule.span ℝ (int_to_rat_coe '' (𝔱 : Set (vec_2 D.n ℚ))) ≤ LinearMap.eqLocus (map_to_real_x δ').mulVecLin LinearMap.id :=
      Submodule.span_le.2 (by
        rintro _ ⟨a, ha, rfl⟩
        exact LinearMap.mem_eqLocus.2 ((e a).trans (congrArg int_to_rat_coe (it.2.2 a ha))))
    exact LinearMap.mem_eqLocus.1 (this max_bound_bounded_arithmetic_instances_3_2.1.2.2)
  obtain ⟨-, sep, -, hP⟩ := h_eigen_cond D x max_bound_bounded_arithmetic_instances_3_2.1.1 δ' it.1.1 it.2.1 fx
  have hp : p.Prime := Fact.out
  have ev : ∀ q : {q : Nat.Primes // q.1 ≠ p},
      ((Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g) ^ f =
        δ'.map (Rat.cast : ℚ → ℚ_[q.1.1]) := fun q =>
    (map_pow (Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g f).symm.trans
      (congrArg (fun m => m.map (· q)) hg)
  obtain ⟨P, hPe, p_eq_maximal_ideal⟩ := hA δ' f p f_i_nonzero hp.pos sep it.2.1 fun l _ hl =>
    ⟨_, ev ⟨⟨l, Fact.out⟩, fun h => hl ⟨1, ((mul_one l).trans h).symm⟩⟩⟩
  have d1 : (aeval δ' P).det ≠ 0 := fun h => it.2.1 ((pow_eq_zero_iff h_combined_param.ne').1
    (by rw [← det_pow, ← hPe, det_pow, h, zero_pow f_i_nonzero.ne']))
  obtain ⟨iso, fix⟩ := hP (P ^ T) (root_set_power p_eq_maximal_ideal T)
  rw [map_pow] at iso fix
  refine ⟨aeval δ' P ^ T, ⟨iso.2.2, ?_, fun a ha => fix a (it.2.2 a ha)⟩, ?_, fun q hq => ?_⟩
  · rw [det_pow]; exact pow_ne_zero _ d1
  · rw [← pow_mul, mul_comm T f, pow_mul, hPe, ← pow_mul]
  obtain ⟨G, hG, h_continuous_on_3⟩ : ∃ G : sq_matrix D.n ℚ_[q.1.1], G ^ f = δ'.map (Rat.cast : ℚ → ℚ_[q.1.1]) ∧
      ∀ k, (g ^ k).map (· q) = G ^ k :=
    ⟨_, ev q, fun k => map_pow (Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g k⟩
  have hB : (aeval δ' P).map (Rat.cast : ℚ → ℚ_[q.1.1]) = aeval (G ^ f) P := by
    rw [aeval_map_commute_galois_descent_and_valuation_bounds, ← hG]
  have hBf : aeval (G ^ f) P ^ f = (G ^ f) ^ combined_param := by
    rw [← hB, hG]
    exact (map_commutes_with_matrix_pow _ _).symm.trans ((congrArg (fun M => M.map (Rat.cast : ℚ → ℚ_[q.1.1])) hPe).trans (map_commutes_with_matrix_pow _ _))
  have hd : IsUnit (aeval (G ^ f) P).det := isUnit_iff_ne_zero.2 fun h => d1 (by
    rw [← hB] at h
    exact (map_eq_zero (Rat.castHom ℚ_[q.1.1])).1 (((Rat.castHom ℚ_[q.1.1]).map_det _).trans h))
  show (aeval δ' P ^ T).map (Rat.cast : ℚ → ℚ_[q.1.1]) = (g ^ (combined_param * T)).map (· q)
  rw [h_continuous_on_3, map_commutes_with_matrix_pow, hB]
  exact aeval_power_order_identity G P f combined_param T hBf hd fun ζ h => by
    obtain ⟨s, hs⟩ := subsequence_convergence q.1 hq
    rw [hs, pow_mul, h_case q.1 ζ f f_i_nonzero h, one_pow]
end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
