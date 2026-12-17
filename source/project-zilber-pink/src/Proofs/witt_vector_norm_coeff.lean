module
public import Proofs.witt_vector_filtration_6
public import Auxiliary.witt_teichmuller_twist

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.principal_element_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.rational_point_def bounded_height_framework.height_bound_implications.Core

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem norm_one_formula {n : ℕ} {ι : Type} (a : spanning_communicator_condition fun _ : ι => n) :
    degree_2 p 1 a = (finsupp_p_weight p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [degree_2, finsupp_p_weight, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [dvd_map, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

private theorem norm_bound_coefficient {n : ℕ} {ι : Type} (hn : 0 < n) {a : spanning_communicator_condition fun _ : ι => n} {b : ℕ}
    (h : degree_2 p 1 a ≤ b) : finsupp_p_weight p a ≤ p ^ (n - 1) * b := by
  rw [norm_one_formula] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Nat.add_sub_cancel]
  have e : (finsupp_p_weight p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) = (finsupp_p_weight p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]
    field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (finsupp_p_weight p a : ℝ) ≤ (p : ℝ) ^ m * b)

private theorem teichmuller_scalar_monomial_eval {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (c : S)
    (y : triplet_structure p ι S) (a : spanning_communicator_condition dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ finsupp_p_weight p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, valuation_weight_filtration.teichmuller_mul_coeff_formula, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [finsupp_p_weight, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem witt_polynomial_map_commutes_witt_vector_filtration_and_weighted_graded {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') {γ : Type} (z : γ → WittVector p S) (P : MvPolynomial γ (WittVector p K)) :
    witt_eval_hom_witt_vector_polynomial_idioms p K (fun a => WittVector.map (φ : S →+* S') (z a)) P =
      WittVector.map (φ : S →+* S') (witt_eval_hom_witt_vector_polynomial_idioms p K z P) := by
  have h : witt_eval_hom_witt_vector_polynomial_idioms p K (fun a => WittVector.map (φ : S →+* S') (z a)) =
      (WittVector.map (φ : S →+* S')).comp (witt_eval_hom_witt_vector_polynomial_idioms p K z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, eval₂_C]
      ext j
      simp [WittVector.map_coeff]
    · simp [witt_eval_hom_witt_vector_polynomial_idioms]
  exact RingHom.congr_fun h P

private theorem ghost_map_commutes_with_ring_hom {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (m : ℕ)
    (D : WittVector p S) : WittVector.map f (witt_partial_sum m D) = witt_partial_sum m (WittVector.map f D) := by
  simp [witt_partial_sum, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]

private theorem truncation_congruence_coefficients {S : Type} [CommRing S] {m : ℕ} {Y T : WittVector p S} (h : matrix_system_scalar m Y T)
    (η : WittVector p S) {j : ℕ} (hj : j < m) : (η * Y).coeff j = (η * T).coeff j := by
  have ht : WittVector.truncate m Y = WittVector.truncate m T :=
    TruncatedWittVector.ext fun i => by rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.2
  have h2 : WittVector.truncate m (η * Y) = WittVector.truncate m (η * T) := by rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun Z : TruncatedWittVector p m S => Z.coeff ⟨j, hj⟩) h2
  simpa only [WittVector.coeff_truncate] using h3

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem coeff_inr_witt_vector_identity (hE : teichmuller_multiplicative_property) {S : Type} [CommRing S] [Algebra K S] [CharP S p]
    (φ : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →ₐ[K] S) (l : β) (y : WittVector p S)
    (hy : WittVector.map (φ : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →+* S) (witt_vector_inl_embedding p K n (β := β) den) * y =
      WittVector.map (φ : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →+* S) (witt_eval_hom_witt_vector_polynomial_idioms p K (fun a => teichm_ller_lift p _ K (.inl a)) (num l)))
    {j : ℕ} (hj : j < n) :
    φ ((witt_vector_right_component p K n den num (.inr l)).coeff j) =
      (φ ((witt_vector_inl_embedding p K n (β := β) den).coeff 0) ^ n) ^ p ^ j *
        (y - WittVector.map (φ : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →+* S) (teichm_ller_lift p _ K (.inr l))).coeff j := by
  have key : WittVector.map (φ : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →+* S) (witt_vector_right_component p K n den num (.inr l)) =
      (y - WittVector.map (φ : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →+* S) (teichm_ller_lift p _ K (.inr l))) *
        (WittVector.map (φ : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →+* S) (witt_vector_inl_embedding p K n (β := β) den) *
          witt_partial_sum n (WittVector.map (φ : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →+* S) (witt_vector_inl_embedding p K n (β := β) den))) := by
    simp only [witt_vector_right_component, Sum.elim_inr, rel, map_mul, map_neg, map_sub, ghost_map_commutes_with_ring_hom]
    rw [← hy]
    simp only [witt_vector_inl_embedding]
    ring
  have h_k_exists_3 := hE p S n (WittVector.map (φ : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →+* S) (witt_vector_inl_embedding p K n (β := β) den))
  have hc : φ ((witt_vector_right_component p K n den num (.inr l)).coeff j) =
      (WittVector.map (φ : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →+* S) (witt_vector_right_component p K n den num (.inr l))).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  rw [hc, key, truncation_congruence_coefficients h_k_exists_3 _ hj, ← map_pow, mul_comm, valuation_weight_filtration.teichmuller_mul_coeff_formula, WittVector.map_coeff]
  all_goals rfl

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type} [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem support_subset_of_degree_bound {b : ℕ} {A : local_chart_data_theta_series_lie_algebra K n (α ⊕ β)} (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b) :
    (distance_bound_for_approximants_probabilistic_independence_bounds p _ K A).support ⊆ bounded_weight_finset_witt_vector_filtration_and_weighted_graded p (fun _ : α ⊕ β => n) b := by
  classical
  intro I hI
  unfold bounded_weight_finset_witt_vector_filtration_and_weighted_graded
  rw [Set.Finite.mem_toFinset]
  show degree_2 p 1 I ≤ b
  by_contra hlt
  push_neg at hlt
  apply MvPolynomial.mem_support_iff.mp hI
  show D p K I A = 0
  by_contra kernel_nonzero
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp kernel_nonzero
  have h1 := (mem_closed_sublevel_iff.1 (mem_set_div_grade I hA)) a (MvPolynomial.mem_support_iff.mpr ha)
  have h2 : 0 ≤ degree_2 p (1 : α ⊕ β → ℝ) a := weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => by simp) a
  linarith

private theorem sum_differential_identity_zero (hE : teichmuller_multiplicative_property) {S : Type} [Field S] [Algebra K S] [CharP S p]
    (φ : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ) {b : ℕ} {A : local_chart_data_theta_series_lie_algebra K n (α ⊕ β)} (hn : 0 < n)
    (hden : witt_denominator_power p K n (β := β) den ≠ 0) (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b) (hV : witt_vanishing_criterion p K n den num A) :
    ∑ I ∈ bounded_weight_finset_witt_vector_filtration_and_weighted_graded p (fun _ : α ⊕ β => n) b, D p K I A * ((witt_vector_inl_embedding p K n (β := β) den).coeff 0 ^
      (n * (p ^ (n - 1) * b - finsupp_p_weight p I)) * ev K _ (witt_vector_right_component p K n den num) (monomial I 1)) = 0 := by
  have hc0 : (witt_vector_inl_embedding p K n (β := β) den).coeff 0 ≠ 0 := by
    intro h
    apply hden
    show (witt_vector_inl_embedding p K n (β := β) den).coeff 0 ^ p ^ (n - 1) = 0
    rw [h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  obtain ⟨d0, moller_character_formula⟩ : ∃ d0, φ ((witt_vector_inl_embedding p K n (β := β) den).coeff 0) = d0 := ⟨_, rfl⟩
  have h_d0_ne_zero : d0 ≠ 0 := fun h => hc0 (hφ (by rw [moller_character_formula, h, map_zero]))
  let X : triplet_structure p (α ⊕ β) S := triplet_structure.map (φ : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →+* S) (teichm_ller_lift p _ K)
  let data_structure_height_bounds_and_theta_series_approximation : WittVector p S := WittVector.map (φ : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →+* S) (witt_vector_inl_embedding p K n (β := β) den)
  have h_coeff_zero : data_structure_height_bounds_and_theta_series_approximation.coeff 0 = d0 := by
    rw [WittVector.map_coeff]
    exact moller_character_formula
  have hU : IsUnit data_structure_height_bounds_and_theta_series_approximation := WittVector.isUnit_of_coeff_zero_ne_zero data_structure_height_bounds_and_theta_series_approximation (by rw [h_coeff_zero]; exact h_d0_ne_zero)
  let y : β → WittVector p S := fun l =>
    WittVector.map (φ : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →+* S) (witt_eval_hom_witt_vector_polynomial_idioms p K (fun a => teichm_ller_lift p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, data_structure_height_bounds_and_theta_series_approximation * y l =
      WittVector.map (φ : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →+* S) (witt_eval_hom_witt_vector_polynomial_idioms p K (fun a => teichm_ller_lift p _ K (.inl a)) (num l)) := fun l => by
    show data_structure_height_bounds_and_theta_series_approximation * (_ * ↑hU.unit⁻¹) = _
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : triplet_structure p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a => WittVector.map (φ : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →+* S) (teichm_ller_lift p _ K (.inl a)) := by
    funext a
    simp [η, X, triplet_structure.map]
  have den_le_n : witt_eval_hom_witt_vector_polynomial_idioms p K ((X + η) ∘ Sum.inl) den = data_structure_height_bounds_and_theta_series_approximation := by
    rw [hxl, witt_polynomial_map_commutes_witt_vector_filtration_and_weighted_graded]
    all_goals rfl
  have eval_split_eq_aeval : ∀ l, witt_eval_hom_witt_vector_polynomial_idioms p K ((X + η) ∘ Sum.inl) (num l) =
      WittVector.map (φ : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →+* S) (witt_eval_hom_witt_vector_polynomial_idioms p K (fun a => teichm_ller_lift p _ K (.inl a)) (num l)) := fun l => by
    rw [hxl, witt_polynomial_map_commutes_witt_vector_filtration_and_weighted_graded]
  have h_homogeneous_in_set : ev K _ (X + η) A = 0 := hV S (X + η) (by rw [den_le_n, h_coeff_zero]; exact h_d0_ne_zero) fun l => by
    rw [den_le_n, eval_split_eq_aeval, ← hy l]
    congr 1
    simp [η]
  have h_phi_eq_ev : ∀ Q, φ Q = ev K _ X Q := fun Q => by
    have h := ev_commutes_with_alg_hom_graded_ideal_witt_constructions (p := p) φ (teichm_ller_lift p (fun _ : α ⊕ β => n) K) Q
    rwa [ev_of_teichmuller] at h
  have h_coeff_bound_16 : ∀ I : spanning_communicator_condition fun _ : α ⊕ β => n, φ (ev K _ (witt_vector_right_component p K n den num) (monomial I 1)) =
      (d0 ^ n) ^ finsupp_p_weight p I * ev K _ η (monomial I 1) := by
    intro I
    rw [ev_commutes_with_alg_hom_graded_ideal_witt_constructions, ← teichmuller_scalar_monomial_eval (d0 ^ n) η I]
    congr 1
    refine eval_congr_on_vars fun l => TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    rcases l with a | l
    · simp [witt_vector_right_component, triplet_structure.map, η]
    · rw [show (triplet_structure.map (φ : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →+* S) (witt_vector_right_component p K n den num) (.inr l)).coeff (i : ℕ) =
          φ ((witt_vector_right_component p K n den num (.inr l)).coeff (i : ℕ)) from WittVector.map_coeff _ _ _,
        coeff_inr_witt_vector_identity den num hE φ l (y l) (hy l) i.2, valuation_weight_filtration.teichmuller_mul_coeff_formula, moller_character_formula]
      all_goals rfl
  have hP : ∀ I ∈ bounded_weight_finset_witt_vector_filtration_and_weighted_graded p (fun _ : α ⊕ β => n) b, finsupp_p_weight p I ≤ p ^ (n - 1) * b := fun I hI => by
    unfold bounded_weight_finset_witt_vector_filtration_and_weighted_graded at hI
    rw [Set.Finite.mem_toFinset] at hI
    exact norm_bound_coefficient hn hI
  apply hφ
  rw [map_zero, map_sum]
  calc ∑ I ∈ bounded_weight_finset_witt_vector_filtration_and_weighted_graded p (fun _ : α ⊕ β => n) b, φ (D p K I A * ((witt_vector_inl_embedding p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - finsupp_p_weight p I)) * ev K _ (witt_vector_right_component p K n den num) (monomial I 1)))
      = ∑ I ∈ bounded_weight_finset_witt_vector_filtration_and_weighted_graded p (fun _ : α ⊕ β => n) b,
          d0 ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [map_mul, map_mul, map_pow, h_coeff_bound_16 I, h_phi_eq_ev (D p K I A), moller_character_formula]
        have e : n * (p ^ (n - 1) * b - finsupp_p_weight p I) + n * finsupp_p_weight p I = n * (p ^ (n - 1) * b) := by
          rw [← mul_add, Nat.sub_add_cancel (hP I hI)]
        rw [← e, pow_add, ← pow_mul d0 n (finsupp_p_weight p I)]
        ring
    _ = d0 ^ (n * (p ^ (n - 1) * b)) * ev K _ (X + η) A := by
        rw [← Finset.mul_sum, ev_add_eq_sum_D X η A (support_subset_of_degree_bound hA)]
    _ = 0 := by rw [h_homogeneous_in_set, mul_zero]

end

end bounded_height_framework.height_bound_implications.principal_element_conditions

theorem bounded_height_framework.height_bound_implications.principal_element_conditions.main_result_45 : bounded_height_framework.height_bound_implications.principal_element_conditions.teichmuller_implies_sum_identity := by
  intro hE p _ K _ _ n α β _ _ den num b A hn hden hA hV
  haveI : CharP (FractionRing (bounded_height_framework.height_bound_implications.rational_point_def.local_chart_data_theta_series_lie_algebra K n (α ⊕ β))) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (bounded_height_framework.height_bound_implications.rational_point_def.local_chart_data_theta_series_lie_algebra K n (α ⊕ β)))).injective p
  exact bounded_height_framework.height_bound_implications.principal_element_conditions.sum_differential_identity_zero den num hE
    (IsScalarTower.toAlgHom K (bounded_height_framework.height_bound_implications.rational_point_def.local_chart_data_theta_series_lie_algebra K n (α ⊕ β)) (FractionRing (bounded_height_framework.height_bound_implications.rational_point_def.local_chart_data_theta_series_lie_algebra K n (α ⊕ β))))
    (IsFractionRing.injective _ _) hn hden hA hV
