import Proofs.mv_polynomial_weight_setup

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds
open entropy_decomposition_determinant NumberField height_bound_monomial_system

namespace number_field_house_bounds

variable {F : Type} [Field F] [NumberField F]

theorem house_bound_at_least_two : 2 ≤ number_field_height_bound_filtration_height_bounds F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hr : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F :=
    div_nonneg (Real.log_nonneg hD) (by positivity)
  have he : 1 ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp hr
  unfold number_field_height_bound_filtration_height_bounds
  nlinarith [one_le_pow₀ (n := 2) hd]

theorem height2_nonneg (x : 𝓞 F) : 0 ≤ normalized_norm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)

theorem norm_nonzero_for_nonzero {x : 𝓞 F} (hx : x ≠ 0) : Algebra.norm ℤ x ≠ 0 := by
  intro h
  have h' : Algebra.norm ℚ (x : F) = 0 := by
    rw [← Algebra.coe_norm_int, h, Int.cast_zero]
  exact hx (by simpa using (Algebra.norm_eq_zero_iff (R := ℚ)).mp h')

theorem log_abs_int_norm_eq {x : 𝓞 F} (hx : x ≠ 0) :
    negation_vector (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  unfold negation_vector
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs (norm_nonzero_for_nonzero hx)

theorem valuation_mul_number_field_house_bounds {a b : 𝓞 F} (ha : a ≠ 0) (hb : b ≠ 0) :
    normalized_norm (a * b) = normalized_norm a + normalized_norm b := by
  unfold normalized_norm
  rw [log_abs_int_norm_eq (mul_ne_zero ha hb), log_abs_int_norm_eq ha, log_abs_int_norm_eq hb, ← add_div, map_mul,
      Int.cast_mul,
    abs_mul, Real.log_mul]
  · exact abs_ne_zero.mpr (by exact_mod_cast norm_nonzero_for_nonzero ha)
  · exact abs_ne_zero.mpr (by exact_mod_cast norm_nonzero_for_nonzero hb)

theorem norm_le_house_pow_finrank_witt_vector_height_bounds_3 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

theorem norm_le_sup_norm (x : 𝓞 F) : normalized_norm x ≤ log_house x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold normalized_norm negation_vector log_house
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((norm_le_house_pow_finrank_witt_vector_height_bounds_3 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem infinitePlace_le_house (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem house_bound_by_embeddings {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem log_height_bound_via_G_prime {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : log_house x ≤
    Real.log B :=
  Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem log_mul_exp {c : ℝ} (hc : 0 < c) (t : ℝ) : Real.log (c * Real.exp t) = Real.log c + t := by
  rw [Real.log_mul hc.ne' (Real.exp_pos t).ne', Real.log_exp]

end number_field_house_bounds

open number_field_house_bounds in
theorem factorization_height_control_from_hypotheses (h₁ : exists_nonzero_product_with_log_bound) (h₂ : house_and_log_bound_property) : factorization_with_height_control := by
  intro F _ _ u hu
  obtain ⟨v, boolean_component_weight, hU⟩ := h₁ F u hu
  obtain ⟨V, hV, hM⟩ := h₁ F v boolean_component_weight
  have hμ : 2 ≤ number_field_height_bound_filtration_height_bounds F := house_bound_at_least_two
  have hcu : 1 ≤ Real.exp (normalized_norm u) := Real.one_le_exp (height2_nonneg u)
  have h_s_c_ne_zero : 1 ≤ Real.exp (normalized_norm v) := Real.one_le_exp (height2_nonneg v)
  obtain ⟨b_in_k0, obtain_witness_2, h_uv_bound, h_fourth_component_2⟩ := h₂ F (u * v) _ (by nlinarith) hU
  obtain ⟨-, h_last_3, -, hypothesis_component⟩ := h₂ F (v * V) _ (by nlinarith) hM
  have hμ0 : 0 < number_field_height_bound_filtration_height_bounds F := by linarith
  have h_projection : normalized_norm v ≤ Real.log (3 * number_field_height_bound_filtration_height_bounds F) := by
    have := h_fourth_component_2
    rw [valuation_mul_number_field_house_bounds hu boolean_component_weight, log_mul_exp (by positivity)] at this
    linarith
  have h_exp_le_height : Real.exp (normalized_norm v) ≤ 3 * number_field_height_bound_filtration_height_bounds F := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * number_field_height_bound_filtration_height_bounds F)]
    exact Real.exp_le_exp.mpr h_projection
  have h_height_bound_14 : 3 * number_field_height_bound_filtration_height_bounds F * Real.exp (normalized_norm v) ≤ 9 * number_field_height_bound_filtration_height_bounds F ^ 2 := by nlinarith
  have nonvanishing_log_representation : Real.log (3 * number_field_height_bound_filtration_height_bounds F) ≤ Real.log (9 * number_field_height_bound_filtration_height_bounds F) :=
    Real.log_le_log (by positivity) (by linarith)
  refine ⟨u * v, V, v * V, by ring, mul_ne_zero boolean_component_weight hV, b_in_k0, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [log_mul_exp hμ0] at h_uv_bound
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ number_field_height_bound_filtration_height_bounds F)
    linarith
  ·
    have h := log_height_bound_via_G_prime (by nlinarith) obtain_witness_2
    rw [log_mul_exp (by positivity)] at h
    linarith [norm_le_sup_norm u]
  ·
    set m := max 1 (house (u : F)) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have place_val_bound : ∀ w : InfinitePlace F, w (V : F) ≤ 9 * number_field_height_bound_filtration_height_bounds F * m := by
      intro w
      have h_u_first := (hU w).1
      have h_sup_w_pos := (hM w).2
      have hwu : w (u : F) ≤ m := (infinitePlace_le_house w _).trans (le_max_right _ _)
      have hwv : 0 ≤ w (v : F) := AbsoluteValue.nonneg _ _
      have hwV : 0 ≤ w (V : F) := AbsoluteValue.nonneg _ _
      push_cast at h_u_first h_sup_w_pos
      rw [map_mul] at h_u_first h_sup_w_pos
      have h1 : number_field_height_bound_filtration_height_bounds F ≤ m * w (v : F) := by nlinarith [mul_le_mul_of_nonneg_right hwu hwv]
      have h2 : number_field_height_bound_filtration_height_bounds F * w (V : F) ≤ number_field_height_bound_filtration_height_bounds F * (9 * number_field_height_bound_filtration_height_bounds F * m) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hwV]
      exact le_of_mul_le_mul_left h2 hμ0
    have h := log_height_bound_via_G_prime (by nlinarith) (house_bound_by_embeddings place_val_bound)
    rw [Real.log_mul (by positivity) (by positivity)] at h
    exact h.trans_eq (add_comm _ _)
  · exact log_height_bound_via_G_prime (by nlinarith) (h_last_3.trans h_height_bound_14)
  · exact hypothesis_component.trans (Real.log_le_log (by positivity) h_height_bound_14)

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

private lemma witt_map_domain_scaling (p : ℕ) {ι ι' : Type} (n : ℕ) (f : ι → ι') (ω : ι → ℝ)
    (ω' : ι' → ℝ) (c : ℝ)
    (hω : ∀ l, ω' (f l) = c * ω l) (e : tree_node_tree_pullback_submodule (fun _ : ι => n) → tree_node_tree_pullback_submodule (fun _ : ι' => n))
    (he : ∀ v, (e v).1 = (f v.1.1, v.1.2)) (a : grid_index_type fun _ : ι => n) :
    degree_2 p ω' (a.mapDomain e) = c * degree_2 p ω a := by
  unfold degree_2
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_smul]), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun v _ => ?_
  simp only [monomial_weight, he, hω, nsmul_eq_mul]
  ring

private lemma support_rename_preimage {σ τ K : Type} [CommRing K] (e : σ → τ) (G : MvPolynomial σ K)
    {d : τ →₀ ℕ} (hd : d ∈ (rename e G).support) : ∃ a ∈ G.support, a.mapDomain e = d := by
  obtain ⟨a, ha, hG⟩ := coeff_rename_ne_zero e G d (mem_support_iff.1 hd)
  exact ⟨a, mem_support_iff.2 hG, ha⟩

theorem filtration_scaling_compatibility_instance : witt_vector_inequality_under_map_filtration_height_bounds_2 := by
  intro p _ K _ ι ι' n f ω ω' c γ hc hω
  constructor
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := support_rename_preimage _ G hd
    have h : degree_2 p ω a ≤ γ := (mem_restrictSupport_iff K).1 hG ha
    refine (witt_map_domain_scaling p n f ω ω' c hω _ ?_ a).trans_le (mul_le_mul_of_nonneg_left h hc)
    exact fun _ => rfl
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := support_rename_preimage _ G hd
    have h : γ ≤ degree_2 p ω a := (mem_restrictSupport_iff K).1 hG ha
    refine (mul_le_mul_of_nonneg_left h hc).trans_eq (witt_map_domain_scaling p n f ω ω' c hω _ ?_ a).symm
    exact fun _ => rfl

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace witt_poly_frobenius_coeff_zero_2

theorem witt_poly_frobenius_coeff_zero (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ)
    (f : ι → ι')
    (l : ι) :
    free_algebra_rename_map K n f ((teichm_ller_lift p (fun _ : ι => n) K l).coeff 0) =
        (teichm_ller_lift p (fun _ : ι' => n) K (f l)).coeff 0 := by
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with h
  · exact rename_X _ _
  · exact map_zero _

end witt_poly_frobenius_coeff_zero_2

theorem main_result_6 : variable_map_preserves_X := by
  intro p _ K _ ι ι' n f l
  rw [map_stab, map_stab, aeval_X, aeval_X, map_pow, witt_poly_frobenius_coeff_zero_2.witt_poly_frobenius_coeff_zero]

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace witt_vector_map_teichmuller_frobenius

theorem map_frobenius_compat (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (l : ι) :
    WittVector.map (free_algebra_rename_map K n f).toRingHom (teichm_ller_lift p (fun _ : ι => n) K l) =
        teichm_ller_lift p (fun _ : ι' => n) K (f l) := by
  refine WittVector.ext fun j => ?_
  simp only [WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with h
  · simp only [free_algebra_rename_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X _ _
  · simp

theorem witt_vector_map_C_composition_witt_vector_map_teichmuller_frobenius (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (a : WittVector p K) :
    WittVector.map (free_algebra_rename_map K n f).toRingHom (WittVector.map (C : K →+* computable_with_exp_bound K fun _ : ι => n) a) =
      WittVector.map (C : K →+* computable_with_exp_bound K fun _ : ι' => n) a := by
  refine WittVector.ext fun j => ?_
  simp [WittVector.map_coeff, free_algebra_rename_map]

end witt_vector_map_teichmuller_frobenius

theorem eval2_rename_witt_vector_compatibility_filtration_height_bounds_3 : eval2_rename_witt_vector_compatibility_filtration_height_bounds_2 := by
  intro p _ ι ι' n f P
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, eval₂_C, witt_vector_map_teichmuller_frobenius.witt_vector_map_C_composition_witt_vector_map_teichmuller_frobenius]
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P l hP => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hP, witt_vector_map_teichmuller_frobenius.map_frobenius_compat]

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace witt_vector_eval_commute

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι ι' κ κ' : Type} {n : ℕ}

theorem ev_map_commute {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (ψ : S →ₐ[K] S')
    (r : tree_lift_data p κ S) (G : computable_with_exp_bound K fun _ : κ => n) :
    ψ (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ => n)
        (fun i => WittVector.map ψ.toRingHom (r i)) G := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

theorem witt_poly_map_eval_commute (h₂ : evaluation_compatibility_under_map_filtration_height_bounds) (f : ι → ι') (e : κ → κ') (r : tree_lift_data p κ (computable_with_exp_bound K fun _ : ι => n))
    (r' : tree_lift_data p κ' (computable_with_exp_bound K fun _ : ι' => n))
    (hr : ∀ i, r' (e i) = WittVector.map (free_algebra_rename_map K n f).toRingHom (r i))
    (G : computable_with_exp_bound K fun _ : κ => n) :
    free_algebra_rename_map K n f (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ' => n) r' (free_algebra_rename_map K n e G) := by
  rw [h₂ p K (computable_with_exp_bound K fun _ : ι' => n) κ κ' n e r' G, ev_map_commute]
  have hasFDeriv_re_of_hasDerivAt : (fun i => r' (e i)) = fun i => WittVector.map (free_algebra_rename_map K n f).toRingHom (r i) := funext hr
  rw [hasFDeriv_re_of_hasDerivAt]

end witt_vector_eval_commute

open witt_vector_eval_commute in
theorem witt_vector_inequality_under_map_filtration_height_bounds_3 (h₁ : witt_vector_inequality_under_map_filtration_height_bounds_2) (h₂ : evaluation_compatibility_under_map_filtration_height_bounds) : witt_vector_eval_commute := by
  intro p _ K _ ι ι' κ κ' n k k' f e r r' hk hr
  rintro _ ⟨x, ⟨G, hG, rfl⟩, rfl⟩
  obtain ⟨const_fn_bound, h_measure_bound_3⟩ := hG
  refine ⟨free_algebra_rename_map K n e G, ⟨?_, ?_⟩, (witt_poly_map_eval_commute h₂ f e r r' hr G).symm⟩
  · have h := (h₁ p K κ κ' n e 1 1 1 1 zero_le_one fun _ => (one_mul _).symm).2 ⟨G, const_fn_bound, rfl⟩
    rwa [one_mul] at h
  · have h := (h₁ p K κ κ' n e 1 1 1 k zero_le_one fun _ => (one_mul _).symm).1 ⟨G, h_measure_bound_3, rfl⟩
    rw [one_mul] at h
    have hmono : weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ' => n) K 1 (k : ℝ) ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ' => n) K 1 (k' : ℝ) := by
      unfold weight_le_submodule_graded_ideal_witt_constructions_2
      exact restrictSupport_mono K fun a (ha : degree_2 p 1 a ≤ (k : ℝ)) =>
          ha.trans (by exact_mod_cast hk)
    exact hmono h

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace witt_poly_ghost_components

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem ghost_component_of_monomial {v : tree_node_tree_pullback_submodule dep} {k : ℕ} {a : grid_index_type dep} (ha : a ∈ ((X v ^ k : computable_with_exp_bound K dep)).support) :
    degree_2 p 1 a = k * monomial_weight p v := by
  classical
  rw [X_pow_eq_monomial] at ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [degree_2, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem weighted_set_monotone {γ γ' : ℝ} (h : γ ≤ γ') {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

def witt_poly_var {n : ℕ} (hn : 0 < n) (l : ι) : tree_node_tree_pullback_submodule fun _ : ι => n := ⟨(l, 0), hn⟩

theorem ghost_component_witt_poly_normalization {n : ℕ} (hn : 0 < n) (l : ι) :
    ((p ^ (n - 1) : ℕ) : ℝ) * monomial_weight p (witt_poly_var hn l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  simp only [monomial_weight, witt_poly_var, Nat.cast_pow, hpn, zero_add, pow_one]
  field_simp

theorem ghost_component_of_power_support {n : ℕ} (hn : 0 < n) (l : ι) (t : ℕ) {a : grid_index_type fun _ : ι => n}
    (ha : a ∈ ((X (witt_poly_var hn l) ^ (p ^ (n - 1) * t) : computable_with_exp_bound K fun _ : ι => n)).support) :
        degree_2 p 1 a = t := by
  rw [ghost_component_of_monomial ha, Nat.cast_mul, mul_comm ((p ^ (n - 1) : ℕ) : ℝ), mul_assoc, ghost_component_witt_poly_normalization, mul_one]

theorem witt_poly_in_bounded_set {n : ℕ} (hn : 0 < n) (l : ι) :
    (X (witt_poly_var hn l) ^ p ^ (n - 1) : computable_with_exp_bound K fun _ : ι => n) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 1 := by
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [← mul_one (p ^ (n - 1))] at ha
  rw [ghost_component_of_power_support hn l 1 ha, Nat.cast_one]
end degrees

variable {p : ℕ} [Fact p.Prime] {ν κ : Type} {n : ℕ}

theorem frobenius_on_witt_poly (hn : 0 < n) (l : ν) :
    map_stab p (fun _ : ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X l) = X (witt_poly_var hn l) ^ p ^ (n - 1) := by
  simp [map_stab, teichm_ller_lift, witt_poly_var, hn]

theorem witt_poly_coeff_zero_eval (hn : 0 < n) (m : witt_vector_over_Zp p) (a b c : ν) :
    (eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
        (C m * X a - X b * X c)).coeff 0 =
      C (m.coeff 0) * X (witt_poly_var hn a) - X (witt_poly_var hn b) * X (witt_poly_var hn c) := by
  change WittVector.constantCoeff _ = _
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, map_sub, map_mul]
  simp [WittVector.map_coeff, teichm_ller_lift, witt_poly_var, hn]

theorem graded_algebra_nat_mul_absorbs {γ : ℝ} (N : ℕ) {Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ν => n}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ) :
    (N : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ν => n) * Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ := by
  rw [← nsmul_eq_mul]
  exact nsmul_mem hQ N

theorem constant_term_power_membership (hn : 0 < n) (r : tree_lift_data p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ν => n)) (i : κ)
    {t k' : ℕ}
    (ht : 1 ≤ t) (main_approximation_existence_e7_padic_matrix_and_dense_action : t ≤ k') : ((r i).coeff 0 ^ p ^ (n - 1)) ^ t ∈ evaluation_submodule_bounded_height_framework p
        (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k' r := by
  rw [← pow_mul, evaluation_submodule_bounded_height_framework]
  refine ⟨X (witt_poly_var hn i) ^ (p ^ (n - 1) * t),
      ⟨mem_closed_superlevel_iff.2 fun a ha => ?_, mem_closed_sublevel_iff.2 fun a ha => ?_⟩, ?_⟩
  · rw [ghost_component_of_power_support hn i t ha]; exact_mod_cast ht
  · rw [ghost_component_of_power_support hn i t ha]; exact_mod_cast main_approximation_existence_e7_padic_matrix_and_dense_action
  · change ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) r (X (witt_poly_var hn i) ^ _) = _
    rw [map_pow, ev, aeval_X]
    rfl

end witt_poly_ghost_components

open witt_poly_ghost_components in
theorem submodule_span_inequality_witt_filtration_height_bounds_3 : witt_poly_ghost_components := by
  intro p _ ν κ n k k' g r i m a b c hn hm hgk hk hr
  rw [frobenius_on_witt_poly hn a, frobenius_on_witt_poly hn b]
  have hR : (r i).coeff 0 = C (m.coeff 0) * X (witt_poly_var hn a) - X (witt_poly_var hn b) * X
      (witt_poly_var hn c) := by
    rw [hr, witt_poly_coeff_zero_eval hn]
  have hm0 : m.coeff 0 ≠ 0 := (hm.map WittVector.constantCoeff).ne_zero
  have hc0 : m.coeff 0 ^ p ^ (n - 1) ≠ 0 := pow_ne_zero _ hm0
  have h_coeff_product : (r i).coeff 0 ^ p ^ (n - 1) =
      C (m.coeff 0 ^ p ^ (n - 1)) * X (witt_poly_var hn a) ^ p ^ (n - 1) -
      X (witt_poly_var hn b) ^ p ^ (n - 1) * X (witt_poly_var hn c) ^ p ^ (n - 1) := by
    rw [hR, sub_pow_char_pow, mul_pow, mul_pow, map_pow]
  have hA : X (witt_poly_var hn a) ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1))⁻¹ *
      ((r i).coeff 0 ^ p ^ (n - 1) + X (witt_poly_var hn b) ^ p ^ (n - 1) * X
          (witt_poly_var hn c) ^ p ^ (n - 1)) := by
    rw [h_coeff_product, sub_add_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ s ?_
  rw [hA, mul_pow, ← map_pow, mul_assoc, ← smul_eq_C_mul, add_pow, Finset.sum_mul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t ht => ?_)
  have divisibility_property_for_object : t ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  have hb := witt_poly_in_bounded_set (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hn b
  have hc := witt_poly_in_bounded_set (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hn c
  rcases Nat.eq_zero_or_pos t with rfl | height_of_finite_family_nonneg
  · rw [pow_zero, one_mul, Nat.sub_zero, mul_pow, show ∀ u v w z :
        computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
    refine weighted_set_monotone ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (graded_algebra_nat_mul_absorbs _ (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hc g)) hy)
    have : g + k ≤ k' := by omega
    have : ((g + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast at this
    linarith
  · rw [show ∀ u v w z : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right
        (constant_term_power_membership hn r i height_of_finite_family_nonneg (k' := k') (by omega))) ?_
    refine weighted_set_monotone ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (graded_algebra_nat_mul_absorbs _ (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hb hc) (g - t))) hy)
    have : (g - t) * 2 + k ≤ k' := by omega
    have : (((g - t) * 2 + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast [Nat.cast_sub divisibility_property_for_object] at this ⊢
    linarith
end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds

end
