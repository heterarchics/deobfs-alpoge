import Proofs.multidegree_valuation
import Proofs.iterated_map_product_bound
import Proofs.witt_vector_truncation_valuation
import Proofs.chamber_height_bounds

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)
open Fintype (card)
open multidegree_valuation

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private lemma valuation_additivity_single_variable (a b : grid_index_type fun _ : Fin 1 => m + 1) :
    degree_2 p (1 : Fin 1 → ℝ) (a + b) = degree_2 p (1 : Fin 1 → ℝ) a + degree_2 p (1 : Fin 1 → ℝ) b := by
  unfold degree_2
  exact map_add _ _ _

private lemma power_coefficients_in_filtered_submodule {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hN : Monotone N) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) (d : ℕ)
    (P : computable_with_exp_bound S fun _ : Fin 1 => m + 1) (hP : ∀ J, P.coeff J ∈ N d) (k : ℕ) :
    ∀ J, (P ^ k).coeff J ∈ N (k * d : ℕ) := by
  classical
  induction k with
  | zero =>
    intro J
    rw [pow_zero, coeff_one]
    split_ifs
    · simpa using h1
    · exact Submodule.zero_mem _
  | succ k ih =>
    intro J
    rw [pow_succ', coeff_mul]
    refine Submodule.sum_mem _ fun q _ => ?_
    exact hN (le_of_eq (by push_cast; ring)) (hmul _ _ _ _ (hP q.1) (ih q.2))

omit [Fact p.Prime] in
private lemma norm_ball_witt_power_coeff {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hN : Monotone N) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) (𝔅 : Submodule K S) (d : ℕ)
    (P : computable_with_exp_bound S fun _ : Fin 1 => m + 1) (hP : ∀ J, P.coeff J ∈ N d)
    (hB : ∀ J, degree_2 p (1 : Fin 1 → ℝ) J ≤ 1 → P.coeff J ∈ 𝔅) (c : ℕ) :
    ∀ J, degree_2 p (1 : Fin 1 → ℝ) J ≤ (c + 1 : ℕ) →
        (P ^ (c + 1)).coeff J ∈ 𝔅 * N ((c + 1) * d : ℕ) := by
  classical
  have hNN : ∀ a b, N a * N b ≤ N (a + b) := fun a b =>
    Submodule.mul_le.mpr fun y hy z hz => hmul _ _ _ _ hy hz
  induction c with
  | zero =>
    intro J left_kernel_of_one_minus_eps
    rw [zero_add, pow_one]
    have hb := hB J (by simpa using left_kernel_of_one_minus_eps)
    have h_coeff_eq_4 : (1 : S) ∈ N ((0 + 1) * d : ℕ) := hN (by positivity) h1
    simpa using Submodule.mul_mem_mul hb h_coeff_eq_4
  | succ c ih =>
    intro J left_kernel_of_one_minus_eps
    rw [pow_succ', coeff_mul]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have bound_add_diophantine_approximation_bounds_7 : degree_2 p (1 : Fin 1 → ℝ) J = degree_2 p 1 q.1 + degree_2 p 1 q.2 := by
      rw [← hq]; exact valuation_additivity_single_variable _ _
    by_cases norm_one_minus_er : degree_2 p (1 : Fin 1 → ℝ) q.1 ≤ 1
    · have hm := Submodule.mul_mem_mul (hB _ norm_one_minus_er)
        (power_coefficients_in_filtered_submodule N hN h1 hmul d P hP (c + 1) q.2)
      refine mul_le_mul' le_rfl (hN ?_) hm
      push_cast; nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    · have h2 : degree_2 p (1 : Fin 1 → ℝ) q.2 ≤ (c + 1 : ℕ) := by
        push_cast at left_kernel_of_one_minus_eps ⊢; linarith
      have hm := Submodule.mul_mem_mul (ih q.2 h2) (hP q.1)
      rw [mul_assoc] at hm
      rw [mul_comm (P.coeff q.1)]
      have hle : N (((c + 1) * d : ℕ) : ℝ) * N (d : ℝ) ≤ N (((c + 1 + 1) * d : ℕ) : ℝ) :=
        (hNN _ _).trans (hN (le_of_eq (by push_cast; ring)))
      have hle' : 𝔅 * (N (((c + 1) * d : ℕ) : ℝ) * N (d : ℝ)) ≤ 𝔅 * N (((c + 1 + 1) * d : ℕ) : ℝ) :=
        mul_le_mul' le_rfl hle
      exact hle' hm

private lemma valuation_arithmetic_inequality (f_is_additive : good_function_property_number_field_approximation_and_witt_vectors) (m d e : ℕ)
    (he : e ≤ step_three (m + 2) 1 (4 * (m + 1) * d)) :
    e + 4 * (m + 1) * d + 1 ≤ step_three (m + 2) 2 d := by
  obtain ⟨hF, -, hG⟩ := f_is_additive (m + 2)
  obtain ⟨is_match_at, -, hsum, -⟩ := hG _ hF
  unfold step_three at he ⊢
  rw [pow_one] at he
  rw [show (9 : ℕ) ^ 2 = 81 by norm_num]
  set F := tower_growth_function_number_field_approximation_and_witt_vectors (m + 2)
  set k := 4 * (m + 1) * d
  have h1 : k ≤ F^[9] k := is_match_at 0 9 k k (by norm_num) le_rfl
  have h2 := (hsum 9 k e k he h1).1
  have h3 : k ≤ F^[1] d := by
    change k ≤ tower_growth_function_number_field_approximation_and_witt_vectors (m + 2) d
    unfold tower_growth_function_number_field_approximation_and_witt_vectors
    have hsq : 4 * (m + 1) * d ≤ (m + 2 + d + 2) ^ 2 := by
      zify; nlinarith [sq_nonneg ((m : ℤ) + 1 - d)]
    refine hsq.trans (Nat.pow_le_pow_right (by omega) ?_)
    nlinarith
  have h4 : F^[9 + 1] k ≤ F^[10] (F^[1] d) := is_match_at _ 10 _ _ (by norm_num) h3
  rw [← Function.iterate_add_apply] at h4
  have h5 : F^[10 + 1] d ≤ F^[81] d := is_match_at _ 81 d d (by norm_num) le_rfl
  have reduction_coordinate_height_dichotomy : e + k + 1 ≤ 1000 * (e + k + e * k + 1) := by nlinarith
  calc e + k + 1 ≤ 1000 * (e + k + e * k + 1) := reduction_coordinate_height_dichotomy
    _ ≤ F^[9 + 1] k := h2
    _ ≤ F^[10 + 1] d := h4
    _ ≤ F^[81] d := h5

private lemma power_in_filtered_submodule_witt_vector_valuation_filtration_3 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) {y : S} {a : ℝ} (hy : y ∈ N a) :
    ∀ n : ℕ, y ^ n ∈ N (n * a) := by
  intro n
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ]
    have := hmul _ _ _ _ ih hy
    convert this using 2
    push_cast
    ring

private lemma product_submodule_membership_witt_vector_valuation_filtration_3 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b))
    (𝔅 : Submodule K S) {u v : ℝ} {a X : S} (ha : a ∈ N u) (hX : X ∈ 𝔅 * N v) :
    a * X ∈ 𝔅 * N (v + u) := by
  rw [mul_comm a X]
  have h1 : X * a ∈ 𝔅 * N v * N u := Submodule.mul_mem_mul hX ha
  rw [mul_assoc] at h1
  have hle : N v * N u ≤ N (v + u) := Submodule.mul_le.2 fun y hy z hz => hmul _ _ _ _ hy hz
  have hle' : 𝔅 * (N v * N u) ≤ 𝔅 * N (v + u) :=
    Submodule.mul_le.2 fun b hb w hw => Submodule.mul_mem_mul hb (hle hw)
  exact hle' h1

theorem main_theorem_chain_six_unconditional : multidegree_valuation := by
  intro span f_is_additive elim m d
  obtain ⟨e, he, H⟩ := elim (m + 2) 1 (m + 1) (4 * (m + 1) * d) (by omega) (by omega)
  have hG := valuation_arithmetic_inequality f_is_additive m d e he
  refine ⟨e, by dsimp only; omega, ?_⟩
  intro p _ hp K S ι _ _ _ _ _ _ _ Q x 𝔅 l t hQ total_coeff_degree ideal_restriction_norm_bound
  dsimp only at hp ⊢
  classical
  obtain ⟨b₀, hb₀, hmax⟩ := Q.support.exists_max_image
    (fun b => Finsupp.weight (weight_excluding_var (p := p) l) b)
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hQ))
  have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)) m
  obtain ⟨α, h_alpha_def⟩ : ∃ α, α = filter_out_index l b₀ := ⟨_, rfl⟩
  have h_pos_infinite_place : Finsupp.weight (weight_excluding_var (p := p) l) α =
      Finsupp.weight (weight_excluding_var (p := p) l) b₀ := by
    have h := finsupp_decomposition l b₀
    rw [← h_alpha_def] at h
    conv_rhs => rw [← h]
    suffices h0 : Finsupp.weight (weight_excluding_var (p := p) l)
        (Finsupp.mapDomain (lift_to_multivariate l) (comap_single_index l b₀)) = 0 by
      rw [map_add, h0, zero_add]
    rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
      (fun _ _ _ => by rw [add_smul])]
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [weight_excluding_var, lift_to_multivariate]
  have hα : ∀ b ∈ Q.support, Finsupp.weight (weight_excluding_var (p := p) l) b ≤
      Finsupp.weight (weight_excluding_var (p := p) l) α := fun b hb => h_pos_infinite_place ▸ hmax b hb
  have h_alpha_eq : ∀ v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1), v.1.1 = l → α v = 0 := by
    intro v boolean_component_weight
    simp [h_alpha_def, filter_out_index, boolean_component_weight]
  obtain ⟨f, hf_def⟩ : ∃ f, f = partial_eval_monomial l α Q := ⟨_, rfl⟩
  have hf : f ≠ 0 := by rw [hf_def, h_alpha_def]; exact substitution_nonzero_multidegree_valuation l Q hb₀
  have coeff_degree_bound : ∀ a ∈ f.support, level_weight p a 0 ≤ d * p ^ m := hf_def ▸ substitution_degree_bound_multidegree_valuation l α Q total_coeff_degree
  have h_eq_aeval : ∀ a ∈ f.support, degree_2 p (1 : Fin 1 → ℝ) a ≤ d := by
    intro a ha
    rw [teichmuller_lift_norm_bounds.weight_one_eval_formula, Fin.sum_univ_one, div_le_iff₀ pm_intertwining]
    exact_mod_cast coeff_degree_bound a ha
  have h_weight_le : ∀ n : ℕ, f ^ n ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 1 => m + 1) K 1 (n * d : ℕ) := by
    intro n
    induction n with
    | zero =>
      refine mem_closed_sublevel_iff.2 fun a ha => ?_
      rw [pow_zero, support_one, Finset.mem_singleton] at ha
      subst ha
      simp [degree_2]
    | succ n ih =>
      rw [pow_succ]
      have := mul_mem_valuation_set_graded_ideal_witt_constructions_2 ih (mem_closed_sublevel_iff.2 h_eq_aeval)
      convert this using 2
      push_cast
      ring
  have hep : e < p := by omega
  obtain ⟨M, J, A, h, height_bound_with_discriminant_height_and_lattice_definitions, h_middle, scaled_eval_bound, comap_eq_p⟩ := H p hep K (f ^ (4 * (m + 1))) (pow_ne_zero _ hf)
    (by simpa [mul_assoc] using h_weight_le (4 * (m + 1)))
  obtain ⟨y, h_y_def_2⟩ : ∃ y : tree_lift_data p (Fin 1) S, y = fun _ => x l := ⟨_, rfl⟩
  obtain ⟨z, z_def⟩ : ∃ z : S, z = (x l).coeff 0 ^ p ^ m := ⟨_, rfl⟩
  obtain ⟨monotone_y, h_r_bound_le_qy, h_span_component, span_property, -, -, -, span_result⟩ := span p K (m + 1) (Fin 1) S y
  obtain ⟨-, -, -, h_span_witness, -, -, -, h_span⟩ := span p K (m + 1) ι S x
  obtain ⟨constant_x_pow_p_minus_1, h_witness_9⟩ : ∃ constant_x_pow_p_minus_1 : Unit → WittVector p S,
      constant_x_pow_p_minus_1 = fun _ => WittVector.teichmuller p ((x l).coeff 0) := ⟨_, rfl⟩
  obtain ⟨h_span_exists, analytic_approx, h_span_component_2, h_span_witness_2, -, -, -, -⟩ := span p K (m + 1) Unit S constant_x_pow_p_minus_1
  have hYX : ∀ k : ℝ, witt_vector_weight_submodule p K (m + 1) y k ≤ witt_vector_weight_submodule p K (m + 1) x k := by
    intro k
    have := h_span (Fin 1) y 1 k (fun _ => by simpa [h_y_def_2] using h_span_witness l)
    simpa using this
  have hTY : ∀ k : ℝ, witt_vector_weight_submodule p K (m + 1) constant_x_pow_p_minus_1 k ≤ witt_vector_weight_submodule p K (m + 1) y k := by
    intro k
    have := span_result Unit constant_x_pow_p_minus_1 1 k (fun _ j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [h_witness_9, WittVector.teichmuller_coeff_zero]
        simpa [h_y_def_2] using span_property 0 0 (Nat.succ_pos m)
      · simp only [h_witness_9, WittVector.teichmuller_coeff_pos _ _ _ hj0]
        exact Submodule.zero_mem _)
    simpa using this
  have hypothesis_z : ∀ k : ℕ, z ^ k ∈ witt_vector_weight_submodule p K (m + 1) constant_x_pow_p_minus_1 k := by
    intro k
    have h0 := h_span_witness_2 () 0 (Nat.succ_pos m)
    have e0 : (constant_x_pow_p_minus_1 ()).coeff 0 = (x l).coeff 0 := by rw [h_witness_9, WittVector.teichmuller_coeff_zero]
    rw [e0] at h0
    have := power_in_filtered_submodule_witt_vector_valuation_filtration_3 _ analytic_approx h_span_component_2 h0 (p ^ m * k)
    rw [z_def, ← pow_mul]
    convert this using 2
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
    push_cast
    field_simp
    ring
  obtain ⟨P, h_p_def⟩ : ∃ P, P = shift p m y f := ⟨_, rfl⟩
  have hPc : ∀ I, P.coeff I = ev K _ y (D p K I f) :=
      fun I => h_p_def ▸ teichmuller_lift_norm_bounds.shift_coeff_derivative y f I
  have hPN : ∀ I, P.coeff I ∈ witt_vector_weight_submodule p K (m + 1) y (d : ℕ) := by
    intro I
    rw [hPc]
    refine Submodule.mem_map.2 ⟨D p K I f, mem_closed_sublevel_iff.2 fun a ha => ?_, rfl⟩
    obtain ⟨b, hb, hbt⟩ := hasse_derivative_support_weight_bound ha
    have h1 := coeff_degree_bound b hb
    have h2 : level_weight p a 0 ≤ level_weight p b 0 := by rw [hbt, Pi.add_apply]; exact Nat.le_add_right _ _
    rw [teichmuller_lift_norm_bounds.weight_one_eval_formula, Fin.sum_univ_one, div_le_iff₀ pm_intertwining]
    exact_mod_cast h2.trans h1
  have theta_in_nonunits : ∀ I, degree_2 p (1 : Fin 1 → ℝ) I ≤ 1 → P.coeff I ∈ 𝔅 := by
    intro I hI
    rw [hPc, h_y_def_2, hf_def, eval_derivative_transfer l x Q α hα h_alpha_eq I, ← teichmuller_lift_norm_bounds.shift_coeff_derivative]
    refine ideal_restriction_norm_bound _ ?_
    have := valuation_bound_mapDomain_shift (p := p) l I b₀ (total_coeff_degree b₀ hb₀)
    rw [← h_alpha_def] at this
    push_cast at this ⊢
    linarith
  have house_pow_le_pow_house := norm_ball_witt_power_coeff _ monotone_y h_r_bound_le_qy h_span_component 𝔅 d P hPN theta_in_nonunits (4 * m + 3)
  have h4 : 4 * m + 3 + 1 = 4 * (m + 1) := by ring
  rw [h4] at house_pow_le_pow_house
  have ev_eq_aeval : ev K (fun _ : Fin 1 => m + 1) y (map_stab p _ K h) = aeval (fun _ : Fin 1 => z) h := by
    simp only [map_stab]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    refine congrArg (fun g => aeval g h) (funext fun i => ?_)
    rw [Nat.add_sub_cancel, map_pow, z_def]
    congr 1
    have hu := teichmuller_lift_norm_bounds.coeff_of_X (p := p) (m := m) (S := K)
      (⟨(i, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule fun _ : Fin 1 => m + 1)
    simp only at hu
    rw [hu]
    simp only [ev, h_y_def_2]
    exact aeval_X _ _
  have h_coeff_degree : aeval (fun _ : Fin 1 => z) h ∈ 𝔅 * witt_vector_weight_submodule p K (m + 1) y
      ((4 * (m + 1) * d : ℕ) + e) := by
    rw [← ev_eq_aeval, scaled_eval_bound, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_mul]
    have hA : ev K _ y (A i) ∈ witt_vector_weight_submodule p K (m + 1) y e := Submodule.mem_map.2 ⟨A i, (comap_eq_p i).2, rfl⟩
    have hD : ev K _ y (D p K (J i) (f ^ (4 * (m + 1)))) = (P ^ (4 * (m + 1))).coeff (J i) := by
      rw [← teichmuller_lift_norm_bounds.shift_coeff_derivative, h_p_def, hf_def, shift, shift, map_pow]
    rw [hD]
    have left_kernel_of_one_minus_eps := (comap_eq_p i).1
    have := product_submodule_membership_witt_vector_valuation_filtration_3 _ h_span_component 𝔅 hA (house_pow_le_pow_house (J i) (by push_cast at left_kernel_of_one_minus_eps ⊢; linarith))
    simpa [mul_assoc] using this
  obtain ⟨s₀, hs₀, exists_orthogonal_nilpotent_element⟩ := h.support.exists_min_image (fun s => s 0)
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp height_bound_with_discriminant_height_and_lattice_definitions))
  have hc₀ : h.coeff s₀ ≠ 0 := mem_support_iff.mp hs₀
  have hsum : ∀ s : Fin 1 →₀ ℕ, (s.sum fun _ n => n) = s 0 := by
    intro s
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_one]
  have hle : ∀ s ∈ h.support, s 0 ≤ e := by
    intro s hs
    have := le_totalDegree hs
    rw [hsum] at this
    omega
  have H_product_rule : ∀ s : Fin 1 →₀ ℕ, (s.prod fun _ k => z ^ k) = z ^ s 0 := by
    intro s
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_one]
  have hgt : ∀ s ∈ h.support.erase s₀, s₀ 0 + 1 ≤ s 0 := by
    intro s hs
    obtain ⟨kernel_nonzero, hs⟩ := Finset.mem_erase.mp hs
    have h1 := exists_orthogonal_nilpotent_element s hs
    have h2 : s 0 ≠ s₀ 0 := fun heq =>
      kernel_nonzero (Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; exact heq)
    omega
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : S,
      w₀ = ∑ s ∈ h.support.erase s₀, h.coeff s • z ^ (s 0 - s₀ 0 - 1) := ⟨_, rfl⟩
  have hH : aeval (fun _ : Fin 1 => z) h = h.coeff s₀ • z ^ s₀ 0 + z ^ (s₀ 0 + 1) * w₀ := by
    conv_lhs => rw [h.as_sum]
    rw [map_sum, ← Finset.add_sum_erase _ _ hs₀, hw₀, Finset.mul_sum]
    congr 1
    · rw [aeval_monomial, H_product_rule, Algebra.smul_def]
    · refine Finset.sum_congr rfl fun s hs => ?_
      rw [aeval_monomial, H_product_rule, Algebra.smul_def, mul_left_comm, ← pow_add]
      have := hgt s hs
      rw [show s₀ 0 + 1 + (s 0 - s₀ 0 - 1) = s 0 by omega]
  have in_witt_submodule : w₀ ∈ witt_vector_weight_submodule p K (m + 1) constant_x_pow_p_minus_1 e := by
    rw [hw₀]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (h_span_exists ?_ (hypothesis_z _))
    have h2 := hle s (Finset.mem_of_mem_erase hs)
    exact_mod_cast (by omega : s 0 - s₀ 0 - 1 ≤ e)
  have h_le_imp : ∀ a b : ℝ, a ≤ b →
      𝔅 * witt_vector_weight_submodule p K (m + 1) y a ≤ 𝔅 * witt_vector_weight_submodule p K (m + 1) y b := fun a b hab =>
    Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu (monotone_y hab hw)
  have valuation_bound : ∀ n : ℕ, ∃ q ∈ witt_vector_weight_submodule p K (m + 1) constant_x_pow_p_minus_1 (n * e : ℕ),
      ∃ β ∈ 𝔅 * witt_vector_weight_submodule p K (m + 1) y (((4 * (m + 1) * d : ℕ) + e) + n * (e + 1) : ℝ),
        z ^ e = z ^ (e + n) * q + β := by
    intro n
    induction n with
    | zero => exact ⟨1, by simpa using analytic_approx, 0, Submodule.zero_mem _, by simp⟩
    | succ n ih =>
      obtain ⟨q, hq, β, hβ, h_witness_33⟩ := ih
      obtain ⟨k, hk⟩ : ∃ k, k = e + n - s₀ 0 := ⟨_, rfl⟩
      have h_le_s0 := hle s₀ hs₀
      have from_membership : z ^ (e + n) = z ^ k * z ^ s₀ 0 := by rw [← pow_add]; congr 1; omega
      have transfer_prop_a : z ^ (e + (n + 1)) = z ^ k * z ^ (s₀ 0 + 1) := by rw [← pow_add]; congr 1; omega
      refine ⟨-((h.coeff s₀)⁻¹ • (w₀ * q)), ?_,
        β + (h.coeff s₀)⁻¹ • (z ^ k * q * aeval (fun _ : Fin 1 => z) h), ?_, ?_⟩
      · refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
        refine h_span_exists ?_ (h_span_component_2 _ _ _ _ in_witt_submodule hq)
        push_cast
        exact le_of_eq (by ring)
      · have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
        refine Submodule.add_mem _ (h_le_imp _ _ ?_ hβ) (Submodule.smul_mem _ _ ?_)
        · push_cast
          linarith
        · have null_space_span_bound_bounded_integral_element : z ^ k * q ∈ witt_vector_weight_submodule p K (m + 1) y ((k : ℝ) + (n * e : ℕ)) :=
            h_span_component _ _ _ _ (hTY _ (hypothesis_z k)) (hTY _ hq)
          refine h_le_imp _ _ ?_ (product_submodule_membership_witt_vector_valuation_filtration_3 _ h_span_component 𝔅 null_space_span_bound_bounded_integral_element h_coeff_degree)
          have hk' : (k : ℝ) ≤ e + n := by exact_mod_cast (by omega : k ≤ e + n)
          have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          push_cast at hk' ⊢
          linarith
      · rw [h_witness_33, from_membership, transfer_prop_a, hH]
        have hai : algebraMap K S (h.coeff s₀)⁻¹ * algebraMap K S (h.coeff s₀) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hc₀, map_one]
        simp only [Algebra.smul_def]
        linear_combination (-(z ^ k * z ^ s₀ 0 * q)) * hai
  obtain ⟨q, hq, β, hβ, h_witness_33⟩ := valuation_bound t
  have hxz : ∀ n : ℕ, (x l).coeff 0 ^ (n * p ^ m) = z ^ n := fun n => by
    rw [z_def, ← pow_mul, mul_comm]
  rw [hxz, hxz, h_witness_33]
  obtain ⟨G, const_fn_bound⟩ : ∃ G, G = step_three (m + 2) 2 d := ⟨_, rfl⟩
  rw [← const_fn_bound] at hG ⊢
  have hN : 4 * (m + 1) * d + e + t * (e + 1) ≤ G * (t + 1) := by
    have := Nat.mul_le_mul_left t (show e + 1 ≤ G by omega)
    nlinarith
  have hN' : t * e ≤ G * (t + 1) := by
    have := Nat.mul_le_mul_left t (show e ≤ G by omega)
    nlinarith
  refine Submodule.add_mem_sup (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_) ?_
  · have := h_span_exists (show ((t * e : ℕ) : ℝ) ≤ ((G * (t + 1) : ℕ) : ℝ) from
      by exact_mod_cast hN') hq
    rwa [h_witness_9] at this
  · refine (Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu (hYX _ (monotone_y ?_ hw))) hβ
    have hR : ((4 * (m + 1) * d + e + t * (e + 1) : ℕ) : ℝ) ≤ ((G * (t + 1) : ℕ) : ℝ) := by
      exact_mod_cast hN
    push_cast at hR ⊢
    linarith

end bounded_height_framework.witt_vector_valuation_filtration

end

namespace bounded_height_framework.witt_vector_valuation_filtration

theorem base_instance : submodule_ideal_membership_prop_v2 := by
  intro K S φ _ _ _ 𝒪 𝓡 𝓕 len G h1 hG hlast
  refine ⟨fun a => Submodule.span K (⋃ b < a, G b), by simp, fun a ha => ⟨?_, fun f => ?_⟩, hlast⟩
  · rw [Submodule.span_le, Set.iUnion₂_subset_iff]
    intro b hb y hy
    exact (hG b (by omega) y hy).1
  · rw [Submodule.span_le, Set.iUnion₂_subset_iff]
    intro b hb y hy
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · have h_c_exists_2 : y ∈ Submodule.span K (⋃ b < a, G b) :=
        Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨b, hb, hy⟩)
      have hmul := Submodule.mul_mem_mul (Submodule.mem_sup_left h_c_exists_2 : y ∈ _ ⊔ 𝓡) h1
      rw [mul_one] at hmul
      exact Submodule.mem_sup_right hmul
    · exact (hG b ha y hy).2 f

end bounded_height_framework.witt_vector_valuation_filtration

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial perturbed_point)

namespace weighted_bound_monotonicity

private theorem antitone_in_t_weighted_bound_monotonicity_3 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {t t' : ℝ}
    (h : t' ≤ t) :
    weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K 1 t ≤ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K 1 t' :=
  restrictSupport_mono K fun _ ha => le_trans h ha

private theorem monotone_in_k_weighted_bound_monotonicity_3 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {k k' : ℝ}
    (h : k ≤ k') :
    weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 k ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 k' :=
  restrictSupport_mono K fun _ ha => le_trans ha h

private theorem antitone_in_tk (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {ι κ : Type}
    {t t' : ℝ} {k k' : ℕ} (ht : t' ≤ t) (hk : k ≤ k') (r : tree_lift_data p κ (witt_mv_polynomial K n ι)) :
    perturbed_point p K n t k r ≤ perturbed_point p K n t' k' r :=
  Submodule.map_mono (inf_le_inf (antitone_in_t_weighted_bound_monotonicity_3 ht) (monotone_in_k_weighted_bound_monotonicity_3 (by exact_mod_cast hk)))

end weighted_bound_monotonicity

open weighted_bound_monotonicity in
theorem witt_vector_monotone_threshold_holds : weighted_bound_monotonicity := by
  intro p _ m K σ ν _ _ _ _ ρ θ θ' k k' Q hθ hk ⟨E, hE, hQ⟩
  exact ⟨E, hE.trans hk, mul_le_mul' (antitone_in_tk p K (m + 1) (by exact_mod_cast hθ) hk _)
    (monotone_in_k_weighted_bound_monotonicity_3 (by exact_mod_cast hk)) hQ⟩

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices

theorem shift_equals_opaque_transform : shift_equals_chain_indicator_transform := by
  intro p _ m K S ι _ _ _ _ _ x Q
  show ev K _ _ Q = ev K _ _ Q
  have h : (fun l => WittVector.map (C : S →+* computable_with_exp_bound S fun _ : ι => m + 1) (x l) +
      ∑ k, WittVector.map C ((1 : Matrix ι ι (WittVector p S)) l k) * teichm_ller_lift p
          (fun _ : ι => m + 1) S k) =
      tree_lift_data.map (C : S →+* computable_with_exp_bound S fun _ : ι => m + 1) x + teichm_ller_lift p _ S := by
    funext l
    simp only [Matrix.one_apply, apply_ite (WittVector.map _), map_one, map_zero, ite_mul, one_mul,
        zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.add_apply]
    rfl
  exact congrArg (fun y => ev K _ y Q) h

end bounded_height_framework.witt_vector_valuation_filtration

end

namespace bounded_height_framework.witt_vector_valuation_filtration
open bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.field_jacobian_criterion_main

namespace trivial_lattice_base_case

private noncomputable def trivial_lattice (d : ℕ) : system_data (Fin d) 0 :=
  system_data.mk Empty Empty.elim d (Function.Embedding.refl _) (fun _ => 0) Fin.elim0

private theorem fin_map_univ_mem (d : ℕ) (i : Fin d) :
    i ∈ Finset.map (trivial_lattice d).e Finset.univ := by
  simp only [trivial_lattice, Finset.mem_map]
  exact ⟨i, Finset.mem_univ i, rfl⟩

private theorem zero_trivial_lattice_base_case (d : ℕ) : (trivial_lattice d).size_parameter_class 0 := by
  refine ⟨(Fintype.card_eq_zero : Fintype.card Empty = 0).le, fun _ => ?_, fun i => Fin.elim0 i⟩
  simp [trivial_lattice, main_estimates_and_descent]

private theorem height_sum_empty_eq_one (k : Type) [Field k] [NumberField k] (c : Empty → k) :
    conductor_sum c = 1 := by
  simp [conductor_sum]

private theorem holds_trivial_lattice_base_case (k : Type) [Field k] (d : ℕ) (c : (trivial_lattice d).γ → k)
    (a : Fin d → k) : nonvanishing_jacobian_on_embedding (trivial_lattice d) c a := by
  refine ⟨fun i hi => absurd (fin_map_univ_mem d i) hi, fun v boolean_component_weight _ => funext fun l => boolean_component_weight l (fin_map_univ_mem d l)⟩

end trivial_lattice_base_case

open trivial_lattice_base_case in
theorem lattice_existence_holds : trivial_lattice_base_case := fun k _ _ d =>
  ⟨trivial_lattice d, Empty.elim, rfl, zero_trivial_lattice_base_case d, height_sum_empty_eq_one k _, holds_trivial_lattice_base_case k d _⟩

end bounded_height_framework.witt_vector_valuation_filtration
