import Proofs.witt_vector_evaluation_3
import Proofs.witt_vector_poly_bound
import Proofs.flat_symbol_witt_vector
import Proofs.teichmuller_witt_scaling
import Proofs.weighted_ideal_valuation_bound
import Proofs.ghost_weight_stratification
import Proofs.weighted_bound_estimates

noncomputable section
namespace bounded_height_framework.Flat.One
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.height_bound_framework
open bounded_height_framework.height_bound_framework.polynomial_data_structure (restricted_evaluation_sum weight_of_element)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

namespace main_polar_statement

section height_data_structure_scheme_height_bounds

theorem fraction_subtraction_inequality {r : ℕ} (f : combinatorial_data_structure r) (s l m : ℕ) (hg : 0 < f.modified_energy_functional s l m) :
    (f.modified_energy_functional s l m : ℝ) ≤ (spectral_decomposition_core m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e) - (f.e + m + 1) := by
  unfold combinatorial_data_structure.modified_energy_functional at hg ⊢
  have h1 : f.e + m + 1 ≤ spectral_decomposition_core m * ((f.e - 1) * l - s * f.e) := by omega
  have h2 : s * f.e ≤ (f.e - 1) * l := by
    by_contra h
    rw [Nat.sub_eq_zero_of_le (by omega), mul_zero] at h1
    omega
  have he : 1 ≤ f.e := by
    by_contra h
    rw [show f.e = 0 by omega] at h2 h1
    simp at h1
  rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub he]
  push_cast
  linarith

theorem e_bounds {r : ℕ} (hr : 1 ≤ r) (f : combinatorial_data_structure r) : 1 ≤ f.e ∧ f.e ≤ r ^ 2 := by
  rcases f with ⟨j, _ | i⟩
  · simp only [combinatorial_data_structure.e, Option.elim]
    exact ⟨hr, by nlinarith⟩
  · simp only [combinatorial_data_structure.e, Option.elim]
    exact ⟨by omega, i.2⟩

end height_data_structure_scheme_height_bounds

section Ring
variable {p : ℕ} [Fact p.Prime] {ι : Type} {m : ℕ}

theorem flat_mul_mem_of_sum_le {I : Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_succ ι m))} {a b : ℝ} {x H : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_succ ι m)}
    (hx : x ∈ I * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ ι m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 a) (hH : H ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ ι m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 b) :
    H * x ∈ I * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ ι m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (a + b) := by
  refine Submodule.mul_induction_on hx (fun i hi n hn => ?_) (fun x y hx hy => ?_)
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [add_comm]; exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 hH hn)
  · rw [mul_add]
    exact add_mem hx hy

theorem map_poly_pow_eq_pow_map (y : ι) (C : ℕ) :
    def_witt_coeff_power p (m + 1) (X y ^ C : MvPolynomial ι ℤ) = map_stab p (constant_succ ι m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X y) ^ C := by
  simp [def_witt_coeff_power, map_pow]

theorem map_X_coeff_formula (y : ι) :
    map_stab p (constant_succ ι m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X y) = (teichm_ller_lift p (constant_succ ι m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y).coeff 0 ^ p ^ m := by
  simp [map_stab, constant_succ]

end Ring

section Part
variable {p : ℕ} [Fact p.Prime] {r s l m k : ℕ}

theorem nat_div_split {N₀ D : ℕ} (hN : N₀ ≤ p ^ m * D) :
    ((p ^ m * D - N₀ : ℕ) : ℝ) / p ^ m + (N₀ : ℝ) / p ^ m = D := by
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [Nat.cast_sub hN, ← add_div]
  push_cast
  field_simp
  ring

theorem weighted_homogeneous_evaluation_flat_one_witt_vector_evaluation (hr : 1 ≤ r) (f : combinatorial_data_structure r) (hk : 4 * (r ^ 2 + 2) * bound_m_times_base s l m + 1 ≤ k)
    (P : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1))) (N₀ : ℕ)
    (hP : P ∈ intersection_submodule_height_bound_framework_4 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (fun j => (punctured_nhdb_image_power j : witt_vector_over_Zp p)) (r ^ 2) l (spectral_decomposition_core m) s)
    (hhom : P.IsWeightedHomogeneous (weight_of_element p (const_fin_fun 2 (m + 1))) N₀) :
    compatible_extension p (m + 1) k combinatorial_data_structure.constraint_vector (masked_perturbed_ratio_flat_main_constructions r) (X (.inr (f, 2)) ^ bound_m_times_base s l m)
      (fun _ : Unit => X (.inr (f, 0)) ^ f.modified_energy_functional s l m) (fun _ => f.modified_energy_functional s l m * f.masked_perturbed_ratio_flat_main_constructions 0) Finset.univ
      (bound_s_l_m s l m + bound_m_times_base s l m * f.masked_perturbed_ratio_flat_main_constructions 2)
      (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)) (fun i => teichm_ller_lift p (fun _ : move_type r => m + 1) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl i)) P) := by
  classical
  haveI : CharP (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨he1, positive_definite_lattice_reduction_holds⟩ := e_bounds hr f
  by_cases hP0 : P = 0
  · subst hP0
    rw [compatible_extension, map_zero, mul_zero]
    exact zero_mem _
  have hPdeg : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (bound_s_l_m s l m : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * ((spectral_decomposition_core m : ℝ) * ((l : ℝ) + s))) = (bound_s_l_m s l m : ℝ) := by
      unfold bound_s_l_m
      push_cast
      ring
    rwa [he] at h
  have hframe : P ∈ evaluation_submodule_height_bound_framework_4 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (punctured_nhdb_image_power f.1 : witt_vector_over_Zp p) f.e
      ((spectral_decomposition_core m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e)) := by
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h f.1 f.e he1 positive_definite_lattice_reduction_holds
  obtain ⟨sup_tangent_det_pos, h_product_bound_6⟩ := bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.polynomial_data_structure.witt_main_theorem_part1.weighted_homogeneous_bound_weighted_bound_estimates_2 hhom
  have hN : N₀ ≤ p ^ m * bound_s_l_m s l m := h_product_bound_6 _ hP0 hPdeg
  have hW := bounded_height_framework.height_bound_framework.polynomial_data_structure.valuation_ring_properties_theorem
  obtain ⟨w, hw1, exists_lift_with_decomposition⟩ := inverse_poly_bound (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := move_type r) (m := m) bounded_height_framework.height_bound_framework.polynomial_data_structure.inverse_existence_with_bounds_proved
    (teichm_ller_lift p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (f, 2)))
  set c := (teichm_ller_lift p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (f, 2))).coeff 0 ^ (m + 1) with h_c_def_4
  set θ : WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := (punctured_nhdb_image_power f.1 : witt_vector_over_Zp p) with hθ
  set L := WittVector.teichmuller p c * teichm_ller_lift p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl 0) with hessian_def
  set U := teichm_ller_lift p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (f, 1)) * w with submatrix_def
  set x : tree_truncation_data p (Fin 2) (combinatorial_structure_probabilistic_independence_bounds_2 p (m + 1) (move_type r)) :=
    ![L, WittVector.map C θ * L + teichm_ller_lift p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (f, 0)) ^ f.e * U] with h_x_def
  set e : tree_truncation_data p (Fin 2) (combinatorial_structure_probabilistic_independence_bounds_2 p (m + 1) (move_type r)) := ![0, Flat.symbol p (m + 1) f.constraint_vector * w] with euler_eval_def
  have homogeneous_scaling_identity : c ^ N₀ * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)) (fun i => teichm_ller_lift p (fun _ : move_type r => m + 1) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl i)) P =
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)) (x + e) P := by
    rw [← bounded_height_framework.height_bound_framework.polynomial_data_structure.witt_teichmuller_bundle p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)) _
      (fun i => teichm_ller_lift p (fun _ : move_type r => m + 1) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl i)) c N₀ P hhom]
    refine congrArg (fun g => g P) (ev_truncate_congruence (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := const_fin_fun 2 (m + 1))
      (z := fun i => WittVector.teichmuller p c * teichm_ller_lift p (fun _ : move_type r => m + 1) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl i))
      (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, L, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := teichmuller_truncation_identity_flat_one_witt_vector_evaluation (p := p) (m := m) f w hw1
      simp only [x, e, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show const_fin_fun 2 (m + 1) 1 = m + 1 from rfl]
      refine hs.trans (congrArg (WittVector.truncate (m + 1)) ?_)
      simp only [L, U, θ]
      ring
  have house_pow_le_pow_house : def_witt_coeff_power p (m + 1) (X (.inr (f, 2)) ^ bound_m_times_base s l m : MvPolynomial (move_type r) ℤ) =
      c ^ (p ^ m * bound_s_l_m s l m - N₀) * c ^ N₀ := by
    rw [map_poly_pow_eq_pow_map, map_X_coeff_formula, ← pow_add, Nat.sub_add_cancel hN, h_c_def_4, ← pow_mul, ← pow_mul]
    congr 1
    unfold bound_m_times_base
    ring
  have existence_special_eigenvector : ∀ (ω : move_type r → ℝ), (∀ l, 0 ≤ ω l) → ∀ Λ : ℝ,
      (m + 1) * ω (.inr (f, 2)) + ω (.inl 0) ≤ Λ →
      f.e * ω (.inr (f, 0)) + ω (.inr (f, 1)) + m * ω (.inr (f, 2)) ≤ Λ →
      ω (.inr (f, 2)) + max (ω (.inl 1)) (ω (.inl 0)) + m * ω (.inr (f, 2)) ≤ Λ →
      c ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) ∧
      witt_vector_poly_bound p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (move_type r) m ω Λ L ∧ witt_vector_poly_bound p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (move_type r) m ω Λ (x 1) ∧
      witt_vector_poly_bound p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (move_type r) m ω Λ (e 1) := by
    intro ω hω Λ hL hY morphism_evaluation_at_points
    have hn := witt_vector_poly_bound.teichm_ller_lift (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m := m) hW hω (.inr (f, 2))
    have h_bound_at_io := exists_lift_with_decomposition ω _ (hω _) hω hn
    have hc : c ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) := by
      have := pow_mem_valuation_set_graded_ideal_witt_constructions_2 hn.poly_bound_coeff_zero (m + 1)
      rw [mul_div_assoc]
      push_cast at this
      exact this
    have h0 := hω (.inr (f, 2))
    have hm0 : 0 ≤ (m : ℝ) * ω (.inr (f, 2)) := mul_nonneg (Nat.cast_nonneg _) h0
    have hc1 : 0 ≤ ((m : ℝ) + 1) * ω (.inr (f, 2)) := by positivity
    have hLc := (witt_vector_poly_bound.trunc_mk_coeff1 hW hω hc1 hc).mul hW hω hc1 (hω _) (witt_vector_poly_bound.teichm_ller_lift hW hω (.inl 0))
    have p_minus_y_bound := (witt_vector_poly_bound.teichm_ller_lift (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m := m) hW hω (.inr (f, 0))).pow hW hω (hω _) f.e
    have hUc := (witt_vector_poly_bound.teichm_ller_lift (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m := m) hW hω (.inr (f, 1))).mul hW hω (hω _) hm0 h_bound_at_io
    have ramification_idx_eq : 0 ≤ (f.e : ℝ) * ω (.inr (f, 0)) := mul_nonneg (Nat.cast_nonneg _) (hω _)
    have hY' := p_minus_y_bound.mul hW hω ramification_idx_eq (add_nonneg (hω _) hm0) hUc
    have coeff_mul_hull := (witt_vector_poly_bound.const (ι := move_type r) (m := m) hW hω θ).mul hW hω le_rfl (add_nonneg hc1 (hω _)) hLc
    have hx1 := coeff_mul_hull.add hW hω (add_nonneg le_rfl (add_nonneg hc1 (hω _))) (add_nonneg ramification_idx_eq (add_nonneg (hω _) hm0)) hY'
    have zero_lin_term_eq_one := (witt_vector_poly_bound.const (ι := move_type r) (m := m) hW hω θ).mul hW hω le_rfl (hω _)
      (witt_vector_poly_bound.teichm_ller_lift hW hω (.inl 0))
    have h_linear_map_2 := (witt_vector_poly_bound.teichm_ller_lift (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m := m) hW hω (.inl 1)).sub_2 hW hω (hω _) (add_nonneg le_rfl (hω _)) zero_lin_term_eq_one
    have hnl := hn.mul hW hω (hω _) (le_max_of_le_left (hω _)) h_linear_map_2
    have hYE := p_minus_y_bound.mul hW hω ramification_idx_eq (hω _) (witt_vector_poly_bound.teichm_ller_lift hW hω (.inr (f, 1)))
    have hZ' := (hnl.sub_2 hW hω (add_nonneg (hω _) (le_max_of_le_left (hω _))) (add_nonneg ramification_idx_eq (hω _)) hYE).mul hW hω
      (le_max_of_le_right (add_nonneg ramification_idx_eq (hω _))) hm0 h_bound_at_io
    simp only [zero_add] at hx1 hZ'
    refine ⟨hc, hLc.mono (by linarith), hx1.mono (max_le (by linarith) (by linarith)), ?_⟩
    have sum_coeff : witt_vector_poly_bound p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (move_type r) m ω Λ (Flat.symbol p (m + 1) f.constraint_vector * w) := by
      rw [flat_symbol_succ_recurrence, ← map_intCast (WittVector.map (p := p) (C : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* combinatorial_structure_probabilistic_independence_bounds_2 p (m + 1) (move_type r))) (punctured_nhdb_image_power f.1)]
      refine hZ'.mono ?_
      have h1 : max (ω (.inr (f, 2)) + max (ω (.inl 1)) (ω (.inl 0)))
          ((f.e : ℝ) * ω (.inr (f, 0)) + ω (.inr (f, 1))) ≤ Λ - m * ω (.inr (f, 2)) :=
        max_le (by linarith) (by linarith)
      linarith
    exact sum_coeff
  have hX := nat_div_split (p := p) (m := m) hN
  have h_log_height_nonneg_4 : 0 ≤ ((p ^ m * bound_s_l_m s l m - N₀ : ℕ) : ℝ) / p ^ m := by positivity
  have log_height_nonneg_4 : 0 ≤ (N₀ : ℝ) / p ^ m := by positivity
  have hA1 : f.e + 2 * m + 2 ≤ 4 * (r ^ 2 + 2) * (m + 1) := by nlinarith [positive_definite_lattice_reduction_holds]
  have from_membership : ((f.e + 2 * m + 2 : ℕ) : ℝ) * bound_s_l_m s l m ≤ k := by
    have h := Nat.mul_le_mul_right (bound_s_l_m s l m) hA1
    have h' : 4 * (r ^ 2 + 2) * (m + 1) * bound_s_l_m s l m = 4 * (r ^ 2 + 2) * bound_m_times_base s l m := by
      unfold bound_m_times_base
      ring
    exact_mod_cast (show (f.e + 2 * m + 2) * bound_s_l_m s l m ≤ k by omega)
  push_cast at from_membership
  have hD0 : (0 : ℝ) ≤ bound_s_l_m s l m := Nat.cast_nonneg _
  have house_one_le_one_house_function_and_theta_polynomials : ∀ l : move_type r, (0 : ℝ) ≤ (1 : move_type r → ℝ) l := fun _ => zero_le_one
  obtain ⟨hc1, complexification_tensor_lift, h_eigenvector_exists, jac_det_field⟩ := existence_special_eigenvector 1 house_one_le_one_house_function_and_theta_polynomials (f.e + m + 2)
    (by simp only [Pi.one_apply, mul_one]; linarith) (by simp only [Pi.one_apply, mul_one]; linarith)
    (by simp only [Pi.one_apply, mul_one, max_self]; linarith)
  have hrel : (f.e : ℝ) * f.masked_perturbed_ratio_flat_main_constructions 0 + f.masked_perturbed_ratio_flat_main_constructions 1 = f.masked_perturbed_ratio_flat_main_constructions 2 + 1 := by exact_mod_cast flat_index_identity f
  have hwt : ∀ l : move_type r, (0 : ℝ) ≤ (masked_perturbed_ratio_flat_main_constructions r l : ℝ) := fun _ => Nat.cast_nonneg _
  obtain ⟨h_aeval_eq_submodule, h_l_zero_2, hx1_applied, h_morphism_eval_2⟩ := existence_special_eigenvector (fun l => (masked_perturbed_ratio_flat_main_constructions r l : ℝ)) hwt ((m + 1) * f.masked_perturbed_ratio_flat_main_constructions 2 + 1)
    (by simp only [masked_perturbed_ratio_flat_main_constructions, Sum.elim_inl, Sum.elim_inr]; push_cast; linarith)
    (by simp only [masked_perturbed_ratio_flat_main_constructions, Sum.elim_inl, Sum.elim_inr]; linarith)
    (by simp only [masked_perturbed_ratio_flat_main_constructions, Sum.elim_inl, Sum.elim_inr, max_self]; push_cast; linarith)
  have h_aeval_bound_2 : ∀ (ω : move_type r → ℝ), (∀ l, 0 ≤ ω l) → ∀ Λ : ℝ, 0 ≤ Λ →
      c ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) →
      witt_vector_poly_bound p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (move_type r) m ω Λ L → witt_vector_poly_bound p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (move_type r) m ω Λ (x 1) →
      witt_vector_poly_bound p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (move_type r) m ω Λ (e 1) →
      c ^ (p ^ m * bound_s_l_m s l m - N₀) * restricted_evaluation_sum p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m P x e ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω
        ((p ^ m * bound_s_l_m s l m - N₀ : ℕ) * ((m + 1) * ω (.inr (f, 2)) / p ^ m) + Λ * ((N₀ : ℝ) / p ^ m)) := by
    intro ω hω Λ hΛ hc hL hx1 he1
    have ideal_restriction_norm_bound := bounded_height_framework.height_bound_framework.polynomial_data_structure.main_result_weighted_homogeneous_ideal_bound_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_succ (move_type r) m) m ω P x e Λ _ hΛ hω ?_ sup_tangent_det_pos
    · exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hc _) ideal_restriction_norm_bound
    · intro i j hj
      fin_cases i
      · refine ⟨hL j hj, ?_⟩
        show (e 0).coeff j ∈ _
        rw [show e 0 = 0 from rfl, WittVector.zero_coeff]
        exact zero_mem _
      · exact ⟨hx1 j hj, he1 j hj⟩
  obtain ⟨R, hR⟩ : ∃ R, restricted_evaluation_sum p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m P x e =
      map_stab p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (.inr (f, 0))) ^ f.modified_energy_functional s l m * R := by
    by_cases hg : 0 < f.modified_energy_functional s l m
    · have h := factorization_existence_flat_one_witt_vector_evaluation (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := move_type r) (m := m) θ f.e
        ((spectral_decomposition_core m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e)) P (.inr (f, 0)) L U e (f.modified_energy_functional s l m) hframe
        (fraction_subtraction_inequality f s l m hg)
      rw [h_x_def]
      exact h
    · exact ⟨restricted_evaluation_sum p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m P x e, by rw [show f.modified_energy_functional s l m = 0 by omega, pow_zero, one_mul]⟩
  have h_comap_eq_6 : c ^ (p ^ m * bound_s_l_m s l m - N₀) * restricted_evaluation_sum p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m P x e =
      map_stab p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (.inr (f, 0))) ^ f.modified_energy_functional s l m *
        (c ^ (p ^ m * bound_s_l_m s l m - N₀) * R) := by
    rw [hR]
    ring
  have hR1 : c ^ (p ^ m * bound_s_l_m s l m - N₀) * R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k : ℝ) := by
    have zero_character_bounded_denominator := h_aeval_bound_2 1 house_one_le_one_house_function_and_theta_polynomials ((f.e : ℝ) + m + 2) (by positivity) hc1
    have integral_valued_implies_bounded_denominator := zero_character_bounded_denominator complexification_tensor_lift
    have norm_inv_two_rat_le_one := integral_valued_implies_bounded_denominator h_eigenvector_exists
    have hq3 := norm_inv_two_rat_le_one jac_det_field
    have h := valuation_power_factor_subtraction (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := move_type r) (m := m) (.inr (f, 0)) (f.modified_energy_functional s l m) 1 _ h_comap_eq_6 hq3
    refine mem_ball_mono h ?_
    simp only [Pi.one_apply, mul_one]
    have hg0 : (0 : ℝ) ≤ f.modified_energy_functional s l m := Nat.cast_nonneg _
    have hsplit : ((p ^ m * bound_s_l_m s l m - N₀ : ℕ) : ℝ) * ((m + 1) / p ^ m) =
        (m + 1) * (((p ^ m * bound_s_l_m s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    have key : ((m : ℝ) + 1) * (((p ^ m * bound_s_l_m s l m - N₀ : ℕ) : ℝ) / p ^ m) +
        ((f.e : ℝ) + m + 2) * ((N₀ : ℝ) / p ^ m) ≤ k := by
      have h1 : ((m : ℝ) + 1) * (((p ^ m * bound_s_l_m s l m - N₀ : ℕ) : ℝ) / p ^ m) +
          ((f.e : ℝ) + m + 2) * ((N₀ : ℝ) / p ^ m) ≤ ((f.e : ℝ) + 2 * m + 2) *
            ((((p ^ m * bound_s_l_m s l m - N₀ : ℕ) : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m) := by
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (f.e : ℝ) + m + 1) h_log_height_nonneg_4,
          mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) log_height_nonneg_4]
      rw [hX] at h1
      linarith
    linarith
  have h_choose_r : c ^ (p ^ m * bound_s_l_m s l m - N₀) * R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (fun l => (masked_perturbed_ratio_flat_main_constructions r l : ℝ)) (((bound_s_l_m s l m + bound_m_times_base s l m * f.masked_perturbed_ratio_flat_main_constructions 2 : ℕ) : ℝ) -
        ((f.modified_energy_functional s l m * f.masked_perturbed_ratio_flat_main_constructions 0 : ℕ) : ℝ)) := by
    have h := valuation_power_factor_subtraction (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := move_type r) (m := m) (.inr (f, 0)) (f.modified_energy_functional s l m) (fun l => (masked_perturbed_ratio_flat_main_constructions r l : ℝ)) _ h_comap_eq_6
      (h_aeval_bound_2 _ hwt (((m : ℝ) + 1) * f.masked_perturbed_ratio_flat_main_constructions 2 + 1) (by positivity) h_aeval_eq_submodule h_l_zero_2 hx1_applied h_morphism_eval_2)
    refine mem_ball_mono h ?_
    simp only [masked_perturbed_ratio_flat_main_constructions, Sum.elim_inr]
    have hsplit : ((p ^ m * bound_s_l_m s l m - N₀ : ℕ) : ℝ) * ((m + 1) * (f.masked_perturbed_ratio_flat_main_constructions 2 : ℝ) / p ^ m) =
        (m + 1) * f.masked_perturbed_ratio_flat_main_constructions 2 * (((p ^ m * bound_s_l_m s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    unfold bound_m_times_base
    push_cast
    have h_pullback_base : (0 : ℝ) ≤ f.masked_perturbed_ratio_flat_main_constructions 2 := Nat.cast_nonneg _
    have key : ((m : ℝ) + 1) * f.masked_perturbed_ratio_flat_main_constructions 2 * (((p ^ m * bound_s_l_m s l m - N₀ : ℕ) : ℝ) / p ^ m) +
        (((m : ℝ) + 1) * f.masked_perturbed_ratio_flat_main_constructions 2 + 1) * ((N₀ : ℝ) / p ^ m) ≤
          bound_s_l_m s l m + (m + 1) * bound_s_l_m s l m * f.masked_perturbed_ratio_flat_main_constructions 2 := by
      have h1 : ((m : ℝ) + 1) * f.masked_perturbed_ratio_flat_main_constructions 2 * (((p ^ m * bound_s_l_m s l m - N₀ : ℕ) : ℝ) / p ^ m) +
          (((m : ℝ) + 1) * f.masked_perturbed_ratio_flat_main_constructions 2 + 1) * ((N₀ : ℝ) / p ^ m) =
            ((m : ℝ) + 1) * f.masked_perturbed_ratio_flat_main_constructions 2 * ((((p ^ m * bound_s_l_m s l m - N₀ : ℕ) : ℝ) / p ^ m) +
              (N₀ : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m := by ring
      rw [h1, hX]
      nlinarith
    linarith
  have mul_ineq : ((N₀ : ℝ) / p ^ m) ≤ k := by
    have h1 : (bound_s_l_m s l m : ℝ) ≤ ((f.e : ℝ) + 2 * m + 2) * bound_s_l_m s l m := by nlinarith
    linarith
  have w_j_eq_val : ∀ j ≤ m, w.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((m : ℝ) * p ^ j / p ^ m) := by
    have h := exists_lift_with_decomposition 1 1 zero_le_one house_one_le_one_house_function_and_theta_polynomials
      (by simpa using witt_vector_poly_bound.teichm_ller_lift (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m := m) hW house_one_le_one_house_function_and_theta_polynomials (.inr (f, 2)))
    intro j hj
    simpa using h j hj
  have hx_mem_3 : ∀ i, ∀ j ≤ m, (x i).coeff j ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (((f.e : ℝ) + m + 2) * p ^ j / p ^ m) := by
    intro i
    fin_cases i
    · exact complexification_tensor_lift
    · exact h_eigenvector_exists
  have hH := flat_evaluation_minus_truncation_in_ideal (p := p) (ι := move_type r) (κ := combinatorial_data_structure r) (m := m) (k := k) combinatorial_data_structure.constraint_vector f P x w
    ((N₀ : ℝ) / p ^ m) ((f.e : ℝ) + m + 2) (m : ℝ) sup_tangent_det_pos mul_ineq (by positivity) (by positivity) hx_mem_3 w_j_eq_val
  have h_power_bound : c ^ (p ^ m * bound_s_l_m s l m - N₀) *
      (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)) (x + e) P - restricted_evaluation_sum p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m P x e) ∈
        symbol_ideal_submodule p (m + 1) k combinatorial_data_structure.constraint_vector := by
    have h := flat_mul_mem_of_sum_le hH (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hc1 (p ^ m * bound_s_l_m s l m - N₀))
    refine SetLike.le_def.1 (mul_le_mul' le_rfl fun z hz => mem_ball_mono hz ?_) h
    simp only [Pi.one_apply, mul_one]
    have hsplit : ((p ^ m * bound_s_l_m s l m - N₀ : ℕ) : ℝ) * ((m + 1) / p ^ m) =
        (m + 1) * (((p ^ m * bound_s_l_m s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    have h1 : (((f.e : ℝ) + m + 2) + m) * ((N₀ : ℝ) / p ^ m) +
        ((m : ℝ) + 1) * (((p ^ m * bound_s_l_m s l m - N₀ : ℕ) : ℝ) / p ^ m) ≤ ((f.e : ℝ) + 2 * m + 2) *
          ((((p ^ m * bound_s_l_m s l m - N₀ : ℕ) : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m) := by
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (f.e : ℝ) + m + 1) h_log_height_nonneg_4]
    rw [hX] at h1
    linarith
  unfold compatible_extension
  rw [house_pow_le_pow_house, mul_assoc, homogeneous_scaling_identity]
  have h_placeholder : c ^ (p ^ m * bound_s_l_m s l m - N₀) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)) (x + e) P =
      c ^ (p ^ m * bound_s_l_m s l m - N₀) * (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)) (x + e) P - restricted_evaluation_sum p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m P x e) +
        map_stab p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (.inr (f, 0))) ^ f.modified_energy_functional s l m *
          (c ^ (p ^ m * bound_s_l_m s l m - N₀) * R) := by
    rw [← h_comap_eq_6]
    ring
  rw [h_placeholder]
  refine add_mem ?_ ?_
  · exact Submodule.mem_sup_right h_power_bound
  · refine Submodule.mem_sup_left ?_
    have h_deformation : map_stab p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (.inr (f, 0))) ^ f.modified_energy_functional s l m ∈
        Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {def_witt_coeff_power p (m + 1) (X (.inr (f, 0)) ^ f.modified_energy_functional s l m : MvPolynomial (move_type r) ℤ)} := by
      rw [map_poly_pow_eq_pow_map]
      exact Submodule.mem_span_singleton_self _
    have hmem := Submodule.mul_mem_mul h_deformation (Submodule.mem_inf.2 ⟨hR1, h_choose_r⟩)
    exact Submodule.mem_iSup_of_mem () (Submodule.mem_iSup_of_mem (Finset.mem_univ ()) hmem)

end Part

end main_polar_statement

end bounded_height_framework.Flat.One
