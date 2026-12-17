import Proofs.hypothesis_chain_props

noncomputable section

open Metric Set

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation valuation_dominance_condition_main_multivariable_approximation)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

namespace covering_data_divisor_valuation_covering_data
variable {y : Fin d → K} (A : covering_data_divisor_valuation_covering_data k y n) {R : Subalgebra k K}

private lemma sigma_b_divides_coefficient (b : Fin A.N) (i : Fin A.M) : A.w i / A.σ b ∈ A.ring b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

private lemma ring_b_le_R (hR : A.tendsto_cubic_bound R) (b : Fin A.N) : A.ring b ≤ R := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  simpa only [div_eq_mul_inv, SetLike.mem_coe] using R.mul_mem (hR.1 i) (hR.2.2 b).1

private lemma z_mem_ring (b : Fin A.N) (i : Fin n) : A.z b i ∈ A.ring b :=
  ((A.invert_coordinate b).2.mem i).1

private lemma eval_poly_mem_ring (b : Fin A.N) : grid_point (A.a b) (A.z b) ∈ A.ring b := Subalgebra.prod_mem _ fun i _ => A.z_mem_ring b i

private lemma eval_poly_ne_zero (b : Fin A.N) : grid_point (A.a b) (A.z b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ((A.invert_coordinate b).2.mem i).2

private lemma mem_R (hR : A.tendsto_cubic_bound R) (b : Fin A.N) : A.cone_weight_ratio b ∈ R := by
  have : (grid_point (A.a b) (A.z b))⁻¹ ∈ R := by
    rw [grid_point, ← Finset.prod_inv_distrib]
    exact R.prod_mem fun i _ => (hR.2.2 b).2.2.2 i
  simpa only [cone_weight_ratio, div_eq_mul_inv] using R.mul_mem (hR.2.2 b).2.1 this

private lemma inv_mem_R (hR : A.tendsto_cubic_bound R) (b : Fin A.N) : (A.cone_weight_ratio b)⁻¹ ∈ R := by
  rw [cone_weight_ratio, inv_div]
  simpa only [div_eq_mul_inv] using R.mul_mem (A.ring_b_le_R hR b (A.eval_poly_mem_ring b)) (hR.2.2 b).2.2.1

private lemma ne_zero_decomposition_potential_bounds {c : ℕ} (hc : A.property_decomposition_potential_bounds_2 c) (b : Fin A.N) : A.cone_weight_ratio b ≠ 0 := div_ne_zero (hc.2 b).1 (A.eval_poly_ne_zero b)

private lemma N_pos {c : ℕ} (hc : A.property_decomposition_potential_bounds_2 c) : 0 < A.N := by
  obtain ⟨b, -⟩ := hc.1 ⊤ fun _ => trivial
  exact Fin.pos b

end covering_data_divisor_valuation_covering_data

variable [Algebra k ℂ]

section Values
variable {R : Subalgebra k K}

private lemma alg_hom_coeval_eq {s : K} (hs : s ∈ R) (φ : complex_points_of_subalgebra R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp only [complex_points_of_subalgebra.val, hs, dite_true]

private lemma alg_hom_val_one (φ : complex_points_of_subalgebra R) : φ.val (1 : K) = 1 := by
  rw [alg_hom_coeval_eq R.one_mem]; exact map_one (show R →ₐ[k] ℂ from φ)

private lemma val_zero_valuation_derivation_defect (φ : complex_points_of_subalgebra R) : φ.val (0 : K) = 0 := by
  rw [alg_hom_coeval_eq R.zero_mem]; exact map_zero (show R →ₐ[k] ℂ from φ)

private lemma valuation_val_mul {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : complex_points_of_subalgebra R) : φ.val (s * t) = φ.val s * φ.val t := by
  rw [alg_hom_coeval_eq (R.mul_mem hs ht), alg_hom_coeval_eq hs, alg_hom_coeval_eq ht]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma val_subtraction {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : complex_points_of_subalgebra R) : φ.val (s - t) = φ.val s - φ.val t := by
  rw [alg_hom_coeval_eq (R.sub_mem hs ht), alg_hom_coeval_eq hs, alg_hom_coeval_eq ht]
  exact map_sub (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma alg_hom_val_pow {s : K} (hs : s ∈ R) (m : ℕ) (φ : complex_points_of_subalgebra R) : φ.val (s ^ m) = φ.val s ^ m := by
  rw [alg_hom_coeval_eq (R.pow_mem hs m), alg_hom_coeval_eq hs]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ m

private lemma val_finite_product {ι : Type} (S : Finset ι) (f : ι → K) (hf : ∀ i ∈ S, f i ∈ R) (φ : complex_points_of_subalgebra R) :
    φ.val (∏ i ∈ S, f i) = ∏ i ∈ S, φ.val (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [alg_hom_val_one]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      valuation_val_mul (hf i (Finset.mem_insert_self i S)) (R.prod_mem fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma alg_hom_val_inv_ne_zero {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) (φ : complex_points_of_subalgebra R) : φ.val s ≠ 0 := by
  intro h
  have := valuation_val_mul hs hs' φ
  rw [mul_inv_cancel₀ h0, alg_hom_val_one, h, zero_mul] at this
  exact one_ne_zero this

private lemma evaluation_map_continuous_on_complex_points (s : K) : Continuous fun φ : complex_points_of_subalgebra R => φ.val s := by
  have : Continuous fun φ : complex_points_of_subalgebra R => fun s : K => φ.val s := continuous_induced_dom
  exact (continuous_apply s).comp this

end Values

namespace covering_data_divisor_valuation_covering_data
variable {y : Fin d → K} (A : covering_data_divisor_valuation_covering_data k y n) {R : Subalgebra k K}

private lemma log_one_plus_norm_identity_on_complex_points (φ : complex_points_of_subalgebra R) : squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp (A.w ∘ A.o)) = 1 + squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp A.next_w) := by
  simp only [squared_norm_sum_main_multivariable_approximation, complex_points_of_subalgebra.to_int_finsupp, Function.comp_apply, Fin.sum_univ_succ, A.one, alg_hom_val_one, norm_one, one_pow, covering_data_divisor_valuation_covering_data.next_w]

private lemma cone_sigma_norm_bound (hR : A.tendsto_cubic_bound R) (hB : weak_weight_structure R) (b : Fin A.N) :
    ∃ B : ℝ, ∀ φ : complex_points_of_subalgebra R, ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp A.next_w)) := by
  obtain ⟨B, hB⟩ := hB (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun _ => hR.1 _) (hR.1 _) (A.dom (A.s b)).1
  exact ⟨B, fun φ => (hB φ).trans_eq (by rw [A.log_one_plus_norm_identity_on_complex_points φ])⟩

omit [Algebra k ℂ] in
private lemma power_membership_preservation {c : ℕ} (hc : A.property_decomposition_potential_bounds_2 c) (b : Fin A.N) (t : K)
    (ht : ∀ b', (A.σ b / A.σ b') ^ c * t ∈ A.ring b') : valuation_dominance_condition_main_multivariable_approximation k (fun j => A.w (A.o j) ^ c) (A.σ b ^ c * t) := by
  intro O hO
  obtain ⟨b', hb'⟩ := hc.1 O hO
  obtain ⟨j, hj⟩ := (A.dom (A.s b')).1 O hO
  refine ⟨j, ?_⟩
  have kernel_nonzero : A.σ b' ≠ 0 := A.ne b'
  have e : A.σ b ^ c * t = (A.σ b / A.σ b') ^ c * t * A.σ b' ^ c := by
    rw [div_pow, mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero c kernel_nonzero)]
  rw [e, map_mul, map_pow, map_pow]
  exact mul_le_of_le_one_of_le ((O.valuation_le_one_iff _).mpr (hb' _ (ht b')))
    (pow_le_pow_left₀ zero_le hj c)

private lemma norm_power_weighted_bound {c : ℕ} (hc : A.property_decomposition_potential_bounds_2 c) (hR : A.tendsto_cubic_bound R) (hB : weak_weight_structure R) (b : Fin A.N) :
    ∃ C : ℝ, ∀ φ : complex_points_of_subalgebra R, ‖φ.val (A.σ b)‖ ^ (2 * c) * (1 + squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp (A.z b))) ≤ C * (1 + squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp A.next_w)) ^ c := by
  have hσ : A.σ b ∈ R := hR.1 _
  have hg : ∀ j, A.w (A.o j) ^ c ∈ R := fun j => pow_mem (hR.1 _) c
  have hz : ∀ i, A.z b i ∈ R := fun i => A.ring_b_le_R hR b (A.z_mem_ring b i)
  obtain ⟨B₀, hB₀⟩ := hB (Fin (n + 1)) (fun j => A.w (A.o j) ^ c) (A.σ b ^ c) hg (pow_mem hσ c) (by
    simpa using A.power_membership_preservation hc b 1 fun b' => by
      rw [mul_one]; exact pow_mem (A.sigma_b_divides_coefficient b' (A.s b)) c)
  choose B hB' using fun i => hB (Fin (n + 1)) (fun j => A.w (A.o j) ^ c) (A.σ b ^ c * A.z b i) hg
    (mul_mem (pow_mem hσ c) (hz i)) (A.power_membership_preservation hc b _ fun b' => ((hc.2 b).2.2.2 b').1 i)
  have hG : ∀ φ : complex_points_of_subalgebra R, squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp fun j => A.w (A.o j) ^ c) ≤ (n + 1) * (1 + squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp A.next_w)) ^ c := by
    intro φ
    rw [← A.log_one_plus_norm_identity_on_complex_points φ]
    have h1 : ∀ j, ‖φ.to_int_finsupp (fun j => A.w (A.o j) ^ c) j‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp (A.w ∘ A.o)) ^ c := fun j => by
      have := Finset.single_le_sum (f := fun i => ‖φ.to_int_finsupp (A.w ∘ A.o) i‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ j)
      simp only [complex_points_of_subalgebra.to_int_finsupp, Function.comp_apply] at this ⊢
      rw [alg_hom_val_pow (hR.1 _), norm_pow, ← pow_mul, mul_comm c 2, pow_mul]
      exact pow_le_pow_left₀ (by positivity) this c
    calc squared_norm_sum_main_multivariable_approximation _ ≤ ∑ _j : Fin (n + 1), squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp (A.w ∘ A.o)) ^ c := Finset.sum_le_sum fun j _ => h1 j
      _ = _ := by simp
  refine ⟨(|B₀| + ∑ i, |B i|) * (n + 1), fun φ => ?_⟩
  have h_min_spec : 0 ≤ squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp fun j => A.w (A.o j) ^ c) := Finset.sum_nonneg fun _ _ => by positivity
  have e0 : ‖φ.val (A.σ b)‖ ^ (2 * c) = ‖φ.val (A.σ b ^ c)‖ ^ 2 := by
    rw [alg_hom_val_pow hσ, norm_pow, ← pow_mul, mul_comm]
  have e1 : ∀ i, ‖φ.val (A.σ b)‖ ^ (2 * c) * ‖φ.to_int_finsupp (A.z b) i‖ ^ 2 = ‖φ.val (A.σ b ^ c * A.z b i)‖ ^ 2 := by
    intro i
    rw [valuation_val_mul (pow_mem hσ c) (hz i), alg_hom_val_pow hσ, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm c 2]
    rfl
  calc ‖φ.val (A.σ b)‖ ^ (2 * c) * (1 + squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp (A.z b)))
      = ‖φ.val (A.σ b ^ c)‖ ^ 2 + ∑ i, ‖φ.val (A.σ b ^ c * A.z b i)‖ ^ 2 := by
        rw [mul_add, mul_one, squared_norm_sum_main_multivariable_approximation, Finset.mul_sum]; simp only [e1]; rw [e0]
    _ ≤ B₀ * squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp fun j => A.w (A.o j) ^ c) + ∑ i, B i * squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp fun j => A.w (A.o j) ^ c) :=
        add_le_add (hB₀ φ) (Finset.sum_le_sum fun i _ => hB' i φ)
    _ ≤ (|B₀| + ∑ i, |B i|) * squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp fun j => A.w (A.o j) ^ c) := by
        rw [add_mul, Finset.sum_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) h_min_spec)
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_abs_self _) h_min_spec)
    _ ≤ (|B₀| + ∑ i, |B i|) * ((n + 1) * (1 + squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp A.next_w)) ^ c) :=
        mul_le_mul_of_nonneg_left (hG φ) (by positivity)
    _ = _ := by ring

private lemma local_chart_compatibility.bounded_on_compact_set {b : Fin A.N} {T : local_data_structure_discriminant_height_main (complex_points_of_subalgebra R) n}
    (hT : A.local_chart_compatibility b T) {s : K} (hs : s ∈ A.ring b) :
    ∃ C : ℝ, ∀ ζ ∈ T.base_preimage, ‖(T.ι ζ).val s‖ ≤ C := by
  obtain ⟨Φ, hΦ, -, ht_second_component⟩ := hT.2
  obtain ⟨C, hC⟩ := (isCompact_closedBall T.c (2 * T.r)).exists_bound_of_continuousOn
    ((evaluation_map_continuous_on_complex_points (R := A.ring b) s).comp_continuousOn hΦ)
  exact ⟨C, fun ζ hζ => (ht_second_component ζ hζ s hs).symm ▸ hC ζ (ball_subset_closedBall hζ.1)⟩

variable {U : structure_with_polynomial_data (complex_points_of_subalgebra R) n}

private lemma potential_shift_membership {c : ℕ} (hc : A.property_decomposition_potential_bounds_2 c) (hR : A.tendsto_cubic_bound R) (hU : main_hypotheses_bundle_discriminant_height_main U A.next_w A.D) :
    U.vertical_independent (A.action_2 U c + (c : ℝ) • U.α) := by
  have hm : ∀ b, A.σ b ^ c * A.cone_weight_ratio b ∈ R := fun b => R.mul_mem (R.pow_mem (hR.1 _) c) (A.mem_R hR b)
  refine ⟨A.N, fun b => complex_points_of_subalgebra.val (A.σ b ^ c * A.cone_weight_ratio b), fun b => hU.weakly_differentiable_of_norm_bounded _ (hm b), fun x _ => ⟨?_, ?_⟩⟩
  · have kernel_nonzero : ∀ b, x.val (A.σ b ^ c * A.cone_weight_ratio b) ≠ 0 := fun b => by
      refine alg_hom_val_inv_ne_zero (hm b) ?_ (mul_ne_zero (pow_ne_zero _ (A.ne _)) (A.ne_zero_decomposition_potential_bounds hc b)) x
      rw [mul_inv, ← inv_pow]
      exact R.mul_mem (R.pow_mem (hR.2.2 b).1 c) (A.inv_mem_R hR b)
    show 0 < ∑ b, ‖x.val (A.σ b ^ c * A.cone_weight_ratio b)‖ ^ 2
    exact Finset.sum_pos' (fun b _ => by positivity)
      ⟨⟨0, A.N_pos hc⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (kernel_nonzero _)) 2⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, covering_data_divisor_valuation_covering_data.action_2, sub_add_cancel]
    rfl

private lemma potential_composition_property (hR : A.tendsto_cubic_bound R) (hU : main_hypotheses_bundle_discriminant_height_main U A.next_w A.D) {b : Fin A.N} {T : local_data_structure_discriminant_height_main (complex_points_of_subalgebra R) n}
    (hT : A.local_chart_compatibility b T) : T.filtration_isomorphic U.α (complex_points_of_subalgebra.val (A.σ b) ∘ T.ι) := by
  have h_sigma_prop : A.σ b ∈ R := hR.1 (A.s b)
  have h_sigma_exists_2 : A.σ b ≠ 0 := A.ne b
  choose C hC using fun i : Fin (n + 1) => local_chart_compatibility.bounded_on_compact_set A hT (A.sigma_b_divides_coefficient b (A.o i))
  obtain ⟨B, hB⟩ := A.cone_sigma_norm_bound hR hU.lift_growth_bounds_height_bound_implication_chain b
  have hM : 0 < ∑ i, C i ^ 2 + 1 := by positivity
  have hB' : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1)), fun ζ hζ => ?_⟩
  set x := T.ι ζ
  have fatou_component : x.val (A.σ b) ≠ 0 := alg_hom_val_inv_ne_zero h_sigma_prop (hR.2.2 b).1 h_sigma_exists_2 x
  have hs : 0 < ‖x.val (A.σ b)‖ ^ 2 := by positivity
  have ht : 0 < 1 + squared_norm_sum_main_multivariable_approximation (x.to_int_finsupp A.next_w) := by unfold squared_norm_sum_main_multivariable_approximation; positivity
  have bound_monotone_exponent : 1 + squared_norm_sum_main_multivariable_approximation (x.to_int_finsupp A.next_w) ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
    rw [← A.log_one_plus_norm_identity_on_complex_points x]
    calc ∑ i, ‖x.to_int_finsupp (A.w ∘ A.o) i‖ ^ 2 ≤ ∑ i, ‖x.val (A.σ b)‖ ^ 2 * C i ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have he : x.to_int_finsupp (A.w ∘ A.o) i = x.val (A.σ b) * x.val (A.w (A.o i) / A.σ b) := by
            rw [← valuation_val_mul h_sigma_prop (A.ring_b_le_R hR b (A.sigma_b_divides_coefficient b (A.o i))), mul_div_cancel₀ _ h_sigma_exists_2]; rfl
          rw [he, norm_mul, mul_pow]
          gcongr
          exact hC i ζ hζ
      _ ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
          rw [← Finset.mul_sum, mul_comm]; gcongr; linarith
  have h_equiv : ‖x.val (A.σ b)‖ ^ 2 ≤ max B 1 * (1 + squared_norm_sum_main_multivariable_approximation (x.to_int_finsupp A.next_w)) :=
    (hB x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
  have hα : U.α x = Real.log (1 + squared_norm_sum_main_multivariable_approximation (x.to_int_finsupp A.next_w)) := by simp only [structure_with_polynomial_data.α, hU.proj]
  refine ⟨fatou_component, ?_⟩
  rw [Function.comp_apply, hα, abs_sub_le_iff]
  constructor
  · have h := Real.log_le_log ht bound_monotone_exponent
    rw [Real.log_mul hM.ne' hs.ne'] at h
    linarith [le_max_left (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1))]
  · have h := Real.log_le_log hs h_equiv
    rw [Real.log_mul hB'.ne' ht.ne'] at h
    linarith [le_max_right (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1))]

private lemma injective_map_property (hy : Function.Injective y) (hR : A.tendsto_cubic_bound R) {b : Fin A.N} {T : local_data_structure_discriminant_height_main (complex_points_of_subalgebra R) n} (hT : A.local_chart_compatibility b T) :
    T.monomial_dominates_vector (complex_points_of_subalgebra.to_int_finsupp y) (A.a b) := by
  obtain ⟨Φ, hΦ, h_cong_fun_eval, ht_second_component⟩ := hT.2
  obtain ⟨l, hl, hq, hg, hg'⟩ := (A.invert_coordinate b).2.monomial
  set q : Fin d → K := fun j => y j / y l
  set m : K := ∏ i, A.z b i ^ A.a b i
  have q_ne_zero_x : ∀ j, q j ∈ A.ring b := hq
  have hgm : distance_p1X_2L q / m ∈ A.ring b := hg
  have h_kernel_membership : m / distance_p1X_2L q ∈ A.ring b := hg'
  have h_abs_m_eq : m ∈ A.ring b := prod_mem fun i _ => pow_mem (A.z_mem_ring b i) _
  have h_g_le_n_2 : distance_p1X_2L q ∈ A.ring b := prod_mem fun i _ => prod_mem fun j _ => sub_mem (q_ne_zero_x i) (q_ne_zero_x j)
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ((A.invert_coordinate b).2.mem i).2
  have hg0 : distance_p1X_2L q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hy ((div_left_inj' hl).mp h)).symm
  have hK := isCompact_closedBall T.c (2 * T.r)
  have hcont : ∀ s : K, ContinuousOn (fun ζ => (Φ ζ).val s) (closedBall T.c (2 * T.r)) :=
    fun s => (evaluation_map_continuous_on_complex_points s).comp_continuousOn hΦ
  have hY : ContinuousOn (fun ζ => (Φ ζ).to_int_finsupp q) (closedBall T.c (2 * T.r)) :=
    continuousOn_pi.mpr fun j => hcont (q j)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hY
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn (hcont (distance_p1X_2L q / m))
  obtain ⟨C₃, nd_coeff_result⟩ := hK.exists_bound_of_continuousOn (hcont (m / distance_p1X_2L q))
  refine ⟨l, fun ζ => (Φ ζ).to_int_finsupp q, max C₁ (max C₂ C₃), hY.mono ball_subset_closedBall, fun ζ hζ => ?_,
    fun ζ hζ => ?_⟩
  · funext j
    rw [Pi.smul_apply, smul_eq_mul]
    show (T.ι ζ).val (y j) = (T.ι ζ).val (y l) * (Φ ζ).val (q j)
    rw [← ht_second_component ζ hζ (q j) (q_ne_zero_x j), ← valuation_val_mul (hR.2.1 l).1 (A.ring_b_le_R hR b (q_ne_zero_x j)), mul_div_cancel₀ _ hl]
  have hζ' := ball_subset_closedBall hζ
  have hm : ∏ i, ζ i ^ A.a b i = (Φ ζ).val m := by
    rw [val_finite_product _ _ fun i _ => pow_mem (A.z_mem_ring b i) _]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [alg_hom_val_pow (A.z_mem_ring b i), ← congrFun (h_cong_fun_eval ζ hζ') i]; rfl
  have sieve_nonzero_cond : distance_p1X_2L ((Φ ζ).to_int_finsupp q) = (Φ ζ).val (distance_p1X_2L q) := by
    unfold distance_p1X_2L
    rw [val_finite_product _ _ fun i _ => prod_mem fun j _ => sub_mem (q_ne_zero_x i) (q_ne_zero_x j)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [val_finite_product _ _ fun j _ => sub_mem (q_ne_zero_x i) (q_ne_zero_x j)]
    exact Finset.prod_congr rfl fun j _ => (val_subtraction (q_ne_zero_x i) (q_ne_zero_x j) _).symm
  have e₁ : (Φ ζ).val (distance_p1X_2L q) = (Φ ζ).val (distance_p1X_2L q / m) * (Φ ζ).val m := by
    rw [← valuation_val_mul hgm h_abs_m_eq, div_mul_cancel₀ _ hm0]
  have e₂ : (Φ ζ).val m = (Φ ζ).val (m / distance_p1X_2L q) * (Φ ζ).val (distance_p1X_2L q) := by
    rw [← valuation_val_mul h_kernel_membership h_g_le_n_2, div_mul_cancel₀ _ hg0]
  refine ⟨(hC₁ ζ hζ').trans (le_max_left _ _), ?_, ?_⟩
  · rw [hm, sieve_nonzero_cond, e₂, norm_mul]
    exact mul_le_mul_of_nonneg_right ((nd_coeff_result ζ hζ').trans ((le_max_right _ _).trans (le_max_right _ _)))
      (norm_nonneg _)
  · rw [hm, sieve_nonzero_cond, e₁, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC₂ ζ hζ').trans ((le_max_left _ _).trans (le_max_right _ _)))
      (norm_nonneg _)

private lemma potential_ratio_property {c : ℕ} (hc : A.property_decomposition_potential_bounds_2 c) (hR : A.tendsto_cubic_bound R) (hU : main_hypotheses_bundle_discriminant_height_main U A.next_w A.D) {b : Fin A.N}
    {T : local_data_structure_discriminant_height_main (complex_points_of_subalgebra R) n} (hT : A.local_chart_compatibility b T) (hon : T.is_valid_path U) :
    T.filtration_isomorphic (A.action_2 U c) fun ζ => T.J (T.ι ζ) / grid_point (A.a b) ζ := by
  have hσ : ∀ b, A.σ b ∈ R := fun b => hR.1 _
  have hF : ∀ b, A.σ b ^ c * A.cone_weight_ratio b ∈ R := fun b => R.mul_mem (R.pow_mem (hσ b) c) (A.mem_R hR b)
  have hg : ∀ b', (A.σ b' / A.σ b) ^ c * (A.cone_weight_ratio b' / A.cone_weight_ratio b) ∈ A.ring b := fun b' => ((hc.2 b').2.2.2 b).2.2
  choose M hM using fun b' => local_chart_compatibility.bounded_on_compact_set A hT (hg b')
  obtain ⟨C₀, hC₀⟩ := A.potential_composition_property hR hU hT
  refine ⟨Real.log (∑ b', M b' ^ 2) + c * C₀, fun ζ hζ => ?_⟩
  obtain ⟨h_sub_eq, hpx⟩ := hon.2.2.2.2 ζ hζ
  obtain ⟨h_sigma_exists_2, hα⟩ := hC₀ ζ hζ
  simp only [Function.comp_apply] at h_sigma_exists_2 hα ⊢
  set x := T.ι ζ
  obtain ⟨hp, left_kernel_of_one_minus_eps⟩ := hT.1 x h_sub_eq
  have denominator_ne_zero_x : grid_point (A.a b) ζ = x.val (grid_point (A.a b) (A.z b)) := by
    rw [← hpx, hp]; unfold grid_point
    rw [val_finite_product _ _ fun i _ => A.ring_b_le_R hR b (A.z_mem_ring b i)]; rfl
  have hvol : x.val (A.atom_2 b) = x.val (A.cone_weight_ratio b) * x.val (grid_point (A.a b) (A.z b)) := by
    rw [← valuation_val_mul (A.mem_R hR b) (A.ring_b_le_R hR b (A.eval_poly_mem_ring b))]
    congr 1; unfold cone_weight_ratio; field_simp [A.eval_poly_ne_zero b]
  have val_lub_ne_zero : x.val (A.atom_2 b) ≠ 0 := alg_hom_val_inv_ne_zero (hR.2.2 b).2.1 (hR.2.2 b).2.2.1 (hc.2 b).1 x
  have l_pos : x.val (A.cone_weight_ratio b) ≠ 0 :=
    alg_hom_val_inv_ne_zero (A.mem_R hR b) (A.inv_mem_R hR b) (A.ne_zero_decomposition_potential_bounds hc b) x
  have hw0 : x.val (grid_point (A.a b) (A.z b)) ≠ 0 := right_ne_zero_of_mul (hvol ▸ val_lub_ne_zero)
  have hq : T.J x / grid_point (A.a b) ζ = x.val (A.cone_weight_ratio b) := by
    rw [left_kernel_of_one_minus_eps, denominator_ne_zero_x, hvol, mul_div_assoc, div_self hw0, mul_one]
  rw [hq]
  refine ⟨l_pos, ?_⟩
  set t : Fin A.N → ℝ := fun b' => ‖x.val (A.σ b' ^ c * A.cone_weight_ratio b')‖ ^ 2 with ht
  have hS : squared_norm_sum_main_multivariable_approximation (x.to_int_finsupp fun b' => A.σ b' ^ c * A.cone_weight_ratio b') = ∑ b', t b' := rfl
  have product_valuation_bound_relation_valuation_construction : t b = (‖x.val (A.σ b)‖ ^ 2) ^ c * ‖x.val (A.cone_weight_ratio b)‖ ^ 2 := by
    simp only [ht, valuation_val_mul (R.pow_mem (hσ b) c) (A.mem_R hR b), alg_hom_val_pow (hσ b), norm_mul, norm_pow, mul_pow]
    rw [← pow_mul]; ring
  have h_t_pow_nonneg : 0 < t b := by rw [product_valuation_bound_relation_valuation_construction]; positivity
  have hle : ∀ b', t b' ≤ M b' ^ 2 * t b := by
    intro b'
    have hK : A.σ b' ^ c * A.cone_weight_ratio b' = ((A.σ b' / A.σ b) ^ c * (A.cone_weight_ratio b' / A.cone_weight_ratio b)) * (A.σ b ^ c * A.cone_weight_ratio b) := by
      have h1 : A.σ b ≠ 0 := A.ne _
      have h2 := A.ne_zero_decomposition_potential_bounds hc b
      rw [div_pow]; field_simp
    have fatou_component : x.val (A.σ b' ^ c * A.cone_weight_ratio b') =
        x.val ((A.σ b' / A.σ b) ^ c * (A.cone_weight_ratio b' / A.cone_weight_ratio b)) * x.val (A.σ b ^ c * A.cone_weight_ratio b) := by
      rw [hK, valuation_val_mul (A.ring_b_le_R hR b (hg b')) (hF b)]
    simp only [ht, fatou_component, norm_mul, mul_pow]
    gcongr
    exact hM b' ζ hζ
  have h_s_le_bound : ∑ b', t b' ≤ (∑ b', M b' ^ 2) * t b := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun b' _ => hle b'
  have h_mult_bound_sum : t b ≤ ∑ b', t b' := Finset.single_le_sum (fun b' _ => by positivity) (Finset.mem_univ b)
  have omega1_relation : 0 < ∑ b', M b' ^ 2 := by
    by_contra h
    nlinarith [not_lt.mp h]
  have h_log_nonneg_7 : Real.log (t b) ≤ Real.log (∑ b', t b') := Real.log_le_log h_t_pow_nonneg h_mult_bound_sum
  have h_log_two_nonneg : Real.log (∑ b', t b') ≤ Real.log (∑ b', M b' ^ 2) + Real.log (t b) := by
    rw [← Real.log_mul omega1_relation.ne' h_t_pow_nonneg.ne']; exact Real.log_le_log (h_t_pow_nonneg.trans_le h_mult_bound_sum) h_s_le_bound
  have w_log_t : Real.log (t b) = c * Real.log (‖x.val (A.σ b)‖ ^ 2) + Real.log (‖x.val (A.cone_weight_ratio b)‖ ^ 2) := by
    rw [product_valuation_bound_relation_valuation_construction, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  obtain ⟨hα1, hα2⟩ := abs_le.mp hα
  have e1 := mul_le_mul_of_nonneg_left hα1 hc0
  have e2 := mul_le_mul_of_nonneg_left hα2 hc0
  unfold covering_data_divisor_valuation_covering_data.action_2
  rw [hS]
  rw [abs_le]; constructor <;> nlinarith

private lemma cone_squared_norm_nonnegativity {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma exp_potential_identity {U : structure_with_polynomial_data (complex_points_of_subalgebra R) n} (hU : main_hypotheses_bundle_discriminant_height_main U A.next_w A.D) (c : ℕ) (x : complex_points_of_subalgebra R) :
    Real.exp (c * U.α x) = (1 + squared_norm_sum_main_multivariable_approximation (x.to_int_finsupp A.next_w)) ^ c := by
  rw [Real.exp_nat_mul, structure_with_polynomial_data.α, hU.proj, Real.exp_log (by linarith [cone_squared_norm_nonnegativity (x.to_int_finsupp A.next_w)])]

private lemma norm_power_exp_bound_decomposition_potential_bounds {c : ℕ} (hc : A.property_decomposition_potential_bounds_2 c) (hR : A.tendsto_cubic_bound R) (hU : main_hypotheses_bundle_discriminant_height_main U A.next_w A.D) {b : Fin A.N}
    {T : local_data_structure_discriminant_height_main (complex_points_of_subalgebra R) n} (hT : A.local_chart_compatibility b T) : ∃ C : ℝ, ∀ x ∈ T.V.Ω,
      ‖x.val (A.σ b)‖ ^ (2 * c) * (1 + squared_norm_sum_main_multivariable_approximation (T.V.p x)) ≤ C * Real.exp (c * U.α x) := by
  obtain ⟨C, hC⟩ := A.norm_power_weighted_bound hc hR hU.lift_growth_bounds_height_bound_implication_chain b
  refine ⟨C, fun x hx => ?_⟩
  rw [(hT.1 x hx).1, A.exp_potential_identity hU]
  exact hC x

private lemma cross_tube_jacobian_bound {c : ℕ} (hc : A.property_decomposition_potential_bounds_2 c) (hR : A.tendsto_cubic_bound R) (hU : main_hypotheses_bundle_discriminant_height_main U A.next_w A.D) {b b' : Fin A.N}
    {T T' : local_data_structure_discriminant_height_main (complex_points_of_subalgebra R) n} (hT : A.local_chart_compatibility b T) (hT' : A.local_chart_compatibility b' T') (h_eigen : T'.is_valid_path U) :
    ∃ C : ℝ, ∀ ζ ∈ T'.base_preimage, ∀ x ∈ T.V.Ω, x = T'.ι ζ →
      ‖x.val (A.σ b)‖ ^ (2 * c) * ‖T'.J x‖ ^ 2 ≤ C * Real.exp (c * U.α x) * ‖T.J x‖ ^ 2 := by
  have hmem := ((hc.2 b).2.2.2 b').2.1
  obtain ⟨C, hC⟩ := local_chart_compatibility.bounded_on_compact_set A hT' hmem
  obtain ⟨B, hB⟩ := A.cone_sigma_norm_bound hR hU.lift_growth_bounds_height_bound_implication_chain b'
  refine ⟨C ^ 2 * B ^ c, fun ζ hζ x hx h_def_specialization => ?_⟩
  have hx' : x ∈ T'.V.Ω := by rw [h_def_specialization]; exact (h_eigen.2.2.2.2 ζ hζ).1
  rw [(hT.1 x hx).2, (hT'.1 x hx').2, A.exp_potential_identity hU]
  set g := (A.σ b / A.σ b') ^ c * (A.atom_2 b' / A.atom_2 b)
  have hg : g ∈ R := A.ring_b_le_R hR b' hmem
  have hσ : ∀ b, A.σ b ∈ R := fun b => hR.1 _
  have fatou_component : ∀ b, A.atom_2 b ∈ R := fun b => (hR.2.2 b).2.1
  have hK : A.σ b ^ c * A.atom_2 b' = g * A.σ b' ^ c * A.atom_2 b := by
    have h1 : A.σ b' ≠ 0 := A.ne _
    have h2 : A.atom_2 b ≠ 0 := (hc.2 b).1
    simp only [g, div_pow]; field_simp
  have complex_sign_to_zmod2 : x.val (A.σ b) ^ c * x.val (A.atom_2 b') = x.val g * x.val (A.σ b') ^ c * x.val (A.atom_2 b) := by
    rw [← alg_hom_val_pow (hσ b), ← valuation_val_mul (R.pow_mem (hσ b) c) (fatou_component b'), hK,
      valuation_val_mul (R.mul_mem hg (R.pow_mem (hσ b') c)) (fatou_component b), valuation_val_mul hg (R.pow_mem (hσ b') c), alg_hom_val_pow (hσ b')]
  have g_plus_two_le_error : ‖x.val g‖ ≤ C := by rw [h_def_specialization]; exact hC ζ hζ
  have hn := congrArg (fun z => ‖z‖ ^ 2) complex_sign_to_zmod2
  simp only [norm_mul, norm_pow, mul_pow] at hn
  have hB' := hB x
  have hB0 : 0 ≤ B := by
    by_contra h
    have : B * (1 + squared_norm_sum_main_multivariable_approximation (x.to_int_finsupp A.next_w)) < 0 := mul_neg_of_neg_of_pos (not_le.mp h) (by linarith [cone_squared_norm_nonnegativity (x.to_int_finsupp A.next_w)])
    linarith [sq_nonneg ‖x.val (A.σ b')‖]
  calc ‖x.val (A.σ b)‖ ^ (2 * c) * ‖x.val (A.atom_2 b')‖ ^ 2
      = ‖x.val g‖ ^ 2 * (‖x.val (A.σ b')‖ ^ 2) ^ c * ‖x.val (A.atom_2 b)‖ ^ 2 := by
        have e1 : ‖x.val (A.σ b)‖ ^ (2 * c) = (‖x.val (A.σ b)‖ ^ c) ^ 2 := by rw [← pow_mul, mul_comm]
        have e2 : (‖x.val (A.σ b')‖ ^ 2) ^ c = (‖x.val (A.σ b')‖ ^ c) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        rw [e1, e2]; exact hn
    _ ≤ C ^ 2 * (B * (1 + squared_norm_sum_main_multivariable_approximation (x.to_int_finsupp A.next_w))) ^ c * ‖x.val (A.atom_2 b)‖ ^ 2 := by
        gcongr
    _ = C ^ 2 * B ^ c * (1 + squared_norm_sum_main_multivariable_approximation (x.to_int_finsupp A.next_w)) ^ c * ‖x.val (A.atom_2 b)‖ ^ 2 := by rw [mul_pow]; ring

end covering_data_divisor_valuation_covering_data

private lemma pullback_growth_class {y : Fin (d + 2) → K} (A : covering_data_divisor_valuation_covering_data k y n) {R : Subalgebra k K} {U : structure_with_polynomial_data (complex_points_of_subalgebra R) n}
    (hy : Function.Injective y) (h0 : y 0 = 0) (h1 : y 1 = 1) (hR : A.tendsto_cubic_bound R) (hU : main_hypotheses_bundle_discriminant_height_main U A.next_w A.D) :
    U.is_admissible_tuple (complex_points_of_subalgebra.to_int_finsupp y) := by
  refine ⟨continuous_pi fun i => evaluation_map_continuous_on_complex_points (y i), fun φ => ⟨fun i j hij => ?_, ?_, ?_⟩,
    fun i => hU.weakly_differentiable_of_norm_bounded _ (hR.2.1 i).1⟩
  · by_contra h
    refine alg_hom_val_inv_ne_zero (R.sub_mem (hR.2.1 i).1 (hR.2.1 j).1) ((hR.2.1 i).2 j) (sub_ne_zero.2 (hy.ne h)) φ ?_
    rw [val_subtraction (hR.2.1 i).1 (hR.2.1 j).1]
    exact sub_eq_zero.2 hij
  · show φ.val (y 0) = 0
    rw [h0, val_zero_valuation_derivation_defect]
  · show φ.val (y 1) = 1
    rw [h1, alg_hom_val_one]

theorem main_chart_compatibility_theorem : chart_compatibility_with_indexed_data := by
  intro k K _ _ _ _ n d c y A R U hy h0 h1 hc hR hU
  refine ⟨pullback_growth_class A hy h0 h1 hR hU, fun N b T hcov hT => ⟨hcov, A.potential_shift_membership hc hR hU,
    fun γ => (hU.weakly_differentiable_of_norm_bounded _ (hR.1 (A.s (b γ)))).1, fun γ => A.potential_composition_property hR hU (hT γ),
    fun γ => A.injective_map_property hy hR (hT γ), fun γ => A.potential_ratio_property hc hR hU (hT γ) (hcov.1 γ),
    fun γ => A.norm_power_exp_bound_decomposition_potential_bounds hc hR hU (hT γ), fun γ γ' => A.cross_tube_jacobian_bound hc hR hU (hT γ) (hT γ') (hcov.1 γ')⟩⟩

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
