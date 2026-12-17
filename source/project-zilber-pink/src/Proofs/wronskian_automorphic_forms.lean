import Mathlib
import Proofs.graded_analytic_functions
import Proofs.analytic_function_closure
import Proofs.chart_directional_derivative

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.analytic_functions_and_graded_rings
open MvPolynomial Classical
open lie_adjugation_intertwining (modular_form_transforms filtration_pair)
open W (refined_local_solution_data cartan_matrix_condition taylor_determinant prime_span_is_prime derivation_as_end structure_ambient_group_axioms embedding_data_automorphic_transfer_framework bounded_integral_element_conjecture_hypothesis_coercions definable_by_bounded_degree_polynomials nonvanishing_up_to_scalar)

section section_ctx_10
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem automorphic_form_linear_combination {ι : Type} (Γ : Subgroup (gl_int D.n)) {k : ℕ} (s : Finset ι) (c : ι → ℂ)
    (g : ι → vec_2 D.n ℝ → ℂ) (hg : ∀ i, modular_form_transforms D Γ k (g i)) : modular_form_transforms D Γ k (fun y => ∑ i ∈ s, c i * g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact gev_const_zero Γ k
  | @insert a s ha ih =>
    have e : (fun y => ∑ i ∈ insert a s, c i * g i y) = c a • g a + fun y => ∑ i ∈ s, c i * g i y := by
      funext y; simp [Finset.sum_insert ha]
    rw [e]; exact gev_add Γ (gev_smul Γ _ (hg a)) ih

theorem homogeneous_poly_eval_scaling_analytic_functions_and_graded_rings {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {n : ℕ} (hP : P.IsHomogeneous n) (t : ℂ)
    (v : ι → ℂ) : eval (fun i => t * v i) P = t ^ n * eval v P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have total_coeff_degree : ∑ i, e i = n := by
    have := hP (mem_support_iff.1 he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

def wronskian_matrix_def (s : vec_2 D.n ℝ → var_index_type D → ℂ) (β : Fin (derivation_as_end D) → vec_2 D.n ℂ) (y : vec_2 D.n ℝ) : Matrix (var_index_type D) (var_index_type D) ℂ :=
  Matrix.of fun j => (Fin.cons (s y j) fun a => prime_span_is_prime D (β a) (s · j) y : var_index_type D → ℂ)

theorem wronskian_row_update_det (s : vec_2 D.n ℝ → var_index_type D → ℂ) (β : Fin (derivation_as_end D) → vec_2 D.n ℂ) (i : var_index_type D) (k : ℕ) (f : vec_2 D.n ℝ → ℂ)
    (y : vec_2 D.n ℝ) : commutator_x β s i k f y = ((wronskian_matrix_def s β y).updateRow i (Fin.cons (k * f y) fun a => prime_span_is_prime D (β a) f y)).det :=
  rfl

theorem wronskian_unit_row_equals (s : vec_2 D.n ℝ → var_index_type D → ℂ) (β : Fin (derivation_as_end D) → vec_2 D.n ℂ) (i : var_index_type D) (y : vec_2 D.n ℝ) :
    commutator_x β s i 1 (s · i) y = taylor_determinant D β s y := by
  rw [wronskian_row_update_det]
  have : (Fin.cons (((1 : ℕ) : ℂ) * s y i) fun a => prime_span_is_prime D (β a) (s · i) y : var_index_type D → ℂ) = wronskian_matrix_def s β y i := by
    simp only [Nat.cast_one, one_mul]; rfl
  rw [this, Matrix.updateRow_eq_self]; rfl

theorem wronskian_off_diagonal_row_zero (s : vec_2 D.n ℝ → var_index_type D → ℂ) (β : Fin (derivation_as_end D) → vec_2 D.n ℂ) {i l : var_index_type D} (hl : l ≠ i)
    (y : vec_2 D.n ℝ) : commutator_x β s i 1 (s · l) y = 0 := by
  rw [wronskian_row_update_det]
  have : (Fin.cons (((1 : ℕ) : ℂ) * s y l) fun a => prime_span_is_prime D (β a) (s · l) y : var_index_type D → ℂ) = wronskian_matrix_def s β y l := by
    simp only [Nat.cast_one, one_mul]; rfl
  rw [this]; exact Matrix.det_updateRow_eq_zero hl

def derivative_row_vector_construction (β : Fin (derivation_as_end D) → vec_2 D.n ℂ) (F : D.X × ℂ → ℂ) (p : D.X × ℂ) : var_index_type D → ℂ :=
  Fin.cons (p.2 * deriv (fun u => F (p.1, u)) p.2) fun a => prime_span_is_prime D (β a) (extend_function_by_zero_analytic_functions_and_graded_rings F p.2) p.1

def wronskian_with_derivative_row (s : vec_2 D.n ℝ → var_index_type D → ℂ) (β : Fin (derivation_as_end D) → vec_2 D.n ℂ) (h : vec_2 D.n ℝ → ℂ) (d : ℕ) (i : var_index_type D)
    (F : D.X × ℂ → ℂ) : D.X × ℂ → ℂ :=
  fun p => p.2 ^ d * h p.1 * ((wronskian_matrix_def s β p.1).updateRow i (derivative_row_vector_construction β F p)).det

def derivation_leibniz_linearity_property (D : data_bundle_almost_complex_lattice_automorphic) (β : Fin (derivation_as_end D) → vec_2 D.n ℂ) : Prop := ∀ a f g (c : ℂ), D.smooth_decay_condition f → D.smooth_decay_condition g → ∀ y ∈ D.X,
  prime_span_is_prime D (β a) (f * g) y = f y * prime_span_is_prime D (β a) g y + g y * prime_span_is_prime D (β a) f y ∧
    ∀ u, Set.EqOn u (c • f + g) D.X → prime_span_is_prime D (β a) u y = c * prime_span_is_prime D (β a) f y + prime_span_is_prime D (β a) g y

theorem derivation_linearity_extracted {β : Fin (derivation_as_end D) → vec_2 D.n ℂ} (hc : derivation_leibniz_linearity_property D β) {f g : vec_2 D.n ℝ → ℂ} (hf : D.smooth_decay_condition f)
    (hg : D.smooth_decay_condition g) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (a : Fin (derivation_as_end D)) (c : ℂ) (u : vec_2 D.n ℝ → ℂ)
    (hu : Set.EqOn u (c • f + g) D.X) : prime_span_is_prime D (β a) u y = c * prime_span_is_prime D (β a) f y + prime_span_is_prime D (β a) g y :=
  (hc a f g c hf hg y hy).2 u hu

theorem derivation_of_constant_is_zero (v : vec_2 D.n ℂ) (c : ℂ) (y : vec_2 D.n ℝ) : prime_span_is_prime D v (fun _ => c) y = 0 := by simp [prime_span_is_prime]

theorem evaluation_additive_analytic_functions_and_graded_rings (F G : D.X × ℂ → ℂ) (t : ℂ) : extend_function_by_zero_analytic_functions_and_graded_rings (F + G) t = extend_function_by_zero_analytic_functions_and_graded_rings F t + extend_function_by_zero_analytic_functions_and_graded_rings G t := by
  funext y; by_cases hy : y ∈ D.X <;> simp [extend_function_by_zero_analytic_functions_and_graded_rings, hy]

theorem evaluation_multiplicative_analytic_functions_and_graded_rings (F G : D.X × ℂ → ℂ) (t : ℂ) : extend_function_by_zero_analytic_functions_and_graded_rings (F * G) t = extend_function_by_zero_analytic_functions_and_graded_rings F t * extend_function_by_zero_analytic_functions_and_graded_rings G t := by
  funext y; by_cases hy : y ∈ D.X <;> simp [extend_function_by_zero_analytic_functions_and_graded_rings, hy]

theorem evaluation_scalar_compatible (c : ℂ) (F : D.X × ℂ → ℂ) (t : ℂ) : extend_function_by_zero_analytic_functions_and_graded_rings (c • F) t = c • extend_function_by_zero_analytic_functions_and_graded_rings F t := by
  funext y; by_cases hy : y ∈ D.X <;> simp [extend_function_by_zero_analytic_functions_and_graded_rings, hy]

theorem evaluation_at_point_analytic_functions_and_graded_rings (F : D.X × ℂ → ℂ) (y : D.X) (t : ℂ) : extend_function_by_zero_analytic_functions_and_graded_rings F t y = F (y, t) := by
  simp [extend_function_by_zero_analytic_functions_and_graded_rings, y.2]

theorem slice_differentiable_analytic_functions_and_graded_rings {F : D.X × ℂ → ℂ} (hF : is_finite_sum_of_polys D F) (y : D.X) : Differentiable ℂ (fun u => F (y, u)) := by
  obtain ⟨ι, _, e, g, -, hF⟩ := hF
  have : (fun u => F (y, u)) = fun u => ∑ i, u ^ e i * g i y := funext fun u => hF (y, u)
  rw [this]
  have h' := Differentiable.sum (u := Finset.univ) (A := fun i (u : ℂ) => u ^ e i * g i y)
    fun i _ => ((differentiable_pow (e i) : Differentiable ℂ fun u : ℂ => u ^ e i)).mul_const (g i y)
  convert h' using 1
  funext u; simp [Finset.sum_apply]

theorem slice_has_smoothness {F : D.X × ℂ → ℂ} (hF : is_finite_sum_of_polys D F) (t : ℂ) : D.smooth_decay_condition (extend_function_by_zero_analytic_functions_and_graded_rings F t) := (slice_of_finite_sum_in_class hF t).1

variable (s : vec_2 D.n ℝ → var_index_type D → ℂ) {β : Fin (derivation_as_end D) → vec_2 D.n ℂ} (h : vec_2 D.n ℝ → ℂ) (d : ℕ)

theorem wronskian_additive (hc : derivation_leibniz_linearity_property D β) {F G : D.X × ℂ → ℂ} (hF : is_finite_sum_of_polys D F) (hG : is_finite_sum_of_polys D G) (i : var_index_type D) :
    wronskian_with_derivative_row s β h d i (F + G) = wronskian_with_derivative_row s β h d i F + wronskian_with_derivative_row s β h d i G := by
  funext ⟨y, t⟩
  have boolean_component_weight : derivative_row_vector_construction β (F + G) (y, t) = derivative_row_vector_construction β F (y, t) + derivative_row_vector_construction β G (y, t) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [derivative_row_vector_construction, Fin.cons_zero, Pi.add_apply]
      first
        | rw [deriv_fun_add ((slice_differentiable_analytic_functions_and_graded_rings hF y) _) ((slice_differentiable_analytic_functions_and_graded_rings hG y) _)]
        | rw [show (fun u => (F + G) (y, u)) = fun u => F (y, u) + G (y, u) from rfl,
            deriv_fun_add ((slice_differentiable_analytic_functions_and_graded_rings hF y) _) ((slice_differentiable_analytic_functions_and_graded_rings hG y) _)]
      ring
    · simp only [derivative_row_vector_construction, Fin.cons_succ, Pi.add_apply]
      have := derivation_linearity_extracted hc (slice_has_smoothness hF t) (slice_has_smoothness hG t) y.2 a 1 (extend_function_by_zero_analytic_functions_and_graded_rings (F + G) t)
        (by intro z _; simp [evaluation_additive_analytic_functions_and_graded_rings])
      rw [this, one_mul]
  simp only [wronskian_with_derivative_row, Pi.add_apply, boolean_component_weight, Matrix.det_updateRow_add]
  ring

end section_ctx_10

section section_ctx_15
variable {D : data_bundle_almost_complex_lattice_automorphic} {M w : ℕ} (s : vec_2 D.n ℝ → var_index_type D → ℂ) {β : Fin (derivation_as_end D) → vec_2 D.n ℂ} (h : vec_2 D.n ℝ → ℂ) (d : ℕ)

theorem wronskian_scalar (hc : derivation_leibniz_linearity_property D β) {F : D.X × ℂ → ℂ} (hF : is_finite_sum_of_polys D F) (c : ℂ) (i : var_index_type D) :
    wronskian_with_derivative_row s β h d i (c • F) = c • wronskian_with_derivative_row s β h d i F := by
  funext ⟨y, t⟩
  have boolean_component_weight : derivative_row_vector_construction β (c • F) (y, t) = c • derivative_row_vector_construction β F (y, t) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [derivative_row_vector_construction, Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
      first
        | rw [deriv_const_mul c ((slice_differentiable_analytic_functions_and_graded_rings hF y) _)]
        | rw [show (fun u => (c • F) (y, u)) = fun u => c * F (y, u) from rfl,
            deriv_const_mul c ((slice_differentiable_analytic_functions_and_graded_rings hF y) _)]
      ring
    · simp only [derivative_row_vector_construction, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      have := derivation_linearity_extracted hc (slice_has_smoothness hF t) (analytic_const_analytic_functions_and_graded_rings (D := D) 0) y.2 a c (extend_function_by_zero_analytic_functions_and_graded_rings (c • F) t)
        (by intro z _; simp [evaluation_scalar_compatible])
      rw [this]; simp [derivation_of_constant_is_zero]
  simp only [wronskian_with_derivative_row, Pi.smul_apply, boolean_component_weight, Matrix.det_updateRow_smul, smul_eq_mul]
  ring

theorem wronskian_levniz (hc : derivation_leibniz_linearity_property D β) {F G : D.X × ℂ → ℂ} (hF : is_finite_sum_of_polys D F) (hG : is_finite_sum_of_polys D G) (i : var_index_type D) :
    wronskian_with_derivative_row s β h d i (F * G) = F * wronskian_with_derivative_row s β h d i G + G * wronskian_with_derivative_row s β h d i F := by
  funext ⟨y, t⟩
  have boolean_component_weight : derivative_row_vector_construction β (F * G) (y, t) = F (y, t) • derivative_row_vector_construction β G (y, t) + G (y, t) • derivative_row_vector_construction β F (y, t) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [derivative_row_vector_construction, Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      first
        | rw [deriv_fun_mul ((slice_differentiable_analytic_functions_and_graded_rings hF y) _) ((slice_differentiable_analytic_functions_and_graded_rings hG y) _)]
        | rw [show (fun u => (F * G) (y, u)) = fun u => F (y, u) * G (y, u) from rfl,
            deriv_fun_mul ((slice_differentiable_analytic_functions_and_graded_rings hF y) _) ((slice_differentiable_analytic_functions_and_graded_rings hG y) _)]
      ring
    · simp only [derivative_row_vector_construction, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [evaluation_multiplicative_analytic_functions_and_graded_rings, (hc a _ _ 0 (slice_has_smoothness hF t) (slice_has_smoothness hG t) y y.2).1, evaluation_at_point_analytic_functions_and_graded_rings, evaluation_at_point_analytic_functions_and_graded_rings]
  simp only [wronskian_with_derivative_row, Pi.add_apply, Pi.mul_apply, boolean_component_weight, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  ring

theorem wronskian_constant_zero (hc : derivation_leibniz_linearity_property D β) (c : ℂ) (i : var_index_type D) : wronskian_with_derivative_row s β h d i (fun _ => c) = 0 := by
  funext ⟨y, t⟩
  have boolean_component_weight : derivative_row_vector_construction β (fun _ => c) (y, t) = 0 := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp [derivative_row_vector_construction]
    · simp only [derivative_row_vector_construction, Fin.cons_succ, Pi.zero_apply]
      have := derivation_linearity_extracted hc (analytic_const_analytic_functions_and_graded_rings (D := D) 0) (analytic_const_analytic_functions_and_graded_rings (D := D) c) y.2 a 0
        (extend_function_by_zero_analytic_functions_and_graded_rings (fun _ => c) t) (by intro z hz; simp [extend_function_by_zero_analytic_functions_and_graded_rings, hz])
      rw [this]; simp [derivation_of_constant_is_zero]
  simp only [wronskian_with_derivative_row, boolean_component_weight, Pi.zero_apply]
  rw [Matrix.det_eq_zero_of_row_eq_zero i (fun j => by simp), mul_zero]

theorem wronskian_of_iterated_derivative (hc : derivation_leibniz_linearity_property D β) {k : ℕ} {g : vec_2 D.n ℝ → ℂ} (hg : D.smooth_decay_condition g) (i : var_index_type D) :
    wronskian_with_derivative_row s β h d i (hat D k g) = hat D (k + d) (fun y => h y * commutator_x β s i k g y) := by
  funext ⟨y, t⟩
  have boolean_component_weight : derivative_row_vector_construction β (hat D k g) (y, t) = t ^ k • (Fin.cons (k * g y) fun a => prime_span_is_prime D (β a) g y : var_index_type D → ℂ) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [derivative_row_vector_construction, Fin.cons_zero, Pi.smul_apply, smul_eq_mul, hat]
      rw [deriv_mul_const ((differentiable_pow k : Differentiable ℂ fun u : ℂ => u ^ k) t), deriv_pow_field]
      rcases k with _ | k
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]; ring
    · simp only [derivative_row_vector_construction, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      have := derivation_linearity_extracted hc hg (analytic_const_analytic_functions_and_graded_rings (D := D) 0) y.2 a (t ^ k) (extend_function_by_zero_analytic_functions_and_graded_rings (hat D k g) t)
        (by intro z hz; simp [extend_function_by_zero_analytic_functions_and_graded_rings, hz, hat])
      rw [this]; simp [derivation_of_constant_is_zero]
  simp only [wronskian_with_derivative_row, boolean_component_weight, Matrix.det_updateRow_smul, hat, wronskian_row_update_det]
  ring

theorem derivation_preserves_analytic_algebra (hc : derivation_leibniz_linearity_property D β) (i : var_index_type D)
    (group_convolution_form : ∀ k f, D.symplectic_change_of_basis M (w * k) f → D.symplectic_change_of_basis M (w * (k + d)) (fun y => h y * commutator_x β s i k f y))
    {F : D.X × ℂ → ℂ} (hF : F ∈ PerfectoidData D M w) : wronskian_with_derivative_row s β h d i F ∈ PerfectoidData D M w := by
  unfold PerfectoidData at hF
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, f, hf, rfl⟩ := hx
    rw [wronskian_of_iterated_derivative s h d hc hf.1.1]
    exact hat_mem_graded_module (group_convolution_form k f hf)
  | algebraMap c =>
    have e : algebraMap ℂ (D.X × ℂ → ℂ) c = fun _ => c := by funext _; simp
    rw [e, wronskian_constant_zero s h d hc]
    exact zero_mem _
  | add x y hx hy ihx ihy =>
    rw [wronskian_additive s h d hc (member_is_finite_sum hx) (member_is_finite_sum hy)]; exact add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    rw [wronskian_levniz s h d hc (member_is_finite_sum hx) (member_is_finite_sum hy)]
    exact add_mem (mul_mem hx ihy) (mul_mem hy ihx)

def derivation_on_analytic_algebra (hc : derivation_leibniz_linearity_property D β) (i : var_index_type D)
    (group_convolution_form : ∀ k f, D.symplectic_change_of_basis M (w * k) f → D.symplectic_change_of_basis M (w * (k + d)) (fun y => h y * commutator_x β s i k f y)) :
    Derivation ℂ (PerfectoidData D M w) (PerfectoidData D M w) :=
  Derivation.mk'
    { toFun := fun r => ⟨wronskian_with_derivative_row s β h d i r.1, derivation_preserves_analytic_algebra s h d hc i group_convolution_form r.2⟩
      map_add' := fun a b => Subtype.ext (wronskian_additive s h d hc (member_is_finite_sum a.2) (member_is_finite_sum b.2) i)
      map_smul' := fun c a => Subtype.ext (wronskian_scalar s h d hc (member_is_finite_sum a.2) c i) }
    fun a b => Subtype.ext (wronskian_levniz s h d hc (member_is_finite_sum a.2) (member_is_finite_sum b.2) i)

theorem derivation_apply_eq_operator (hc : derivation_leibniz_linearity_property D β) (i : var_index_type D)
    (group_convolution_form : ∀ k f, D.symplectic_change_of_basis M (w * k) f → D.symplectic_change_of_basis M (w * (k + d)) (fun y => h y * commutator_x β s i k f y)) (r : PerfectoidData D M w) :
    (derivation_on_analytic_algebra s h d hc i group_convolution_form r).1 = wronskian_with_derivative_row s β h d i r.1 := rfl

theorem aeval_first_component_eq_eval_analytic_functions_and_graded_rings {σ : Type} (x : σ → PerfectoidData D M w) (P : MvPolynomial σ ℂ) (p : D.X × ℂ) :
    (aeval x P : PerfectoidData D M w).1 p = eval (fun j => (x j).1 p) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.aeval_C]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP => simp [hP]

end section_ctx_15

variable (S : zeta_measure_structure)

theorem main_result_from_inductive_hypothesis (h5 : F.gram_matrix_determinant) (hB : derivative_properties)
    (hint : ∀ (D : data_bundle_almost_complex_lattice_automorphic) Γ M w Ξ Y s 𝔇 β h, matrix_inverse_data S D Γ M w Ξ Y s 𝔇 β h → ∀ x : var_index_type D → PerfectoidData D M w,
      (∀ i, (x i).1 = hat D 1 (s · i)) → ∀ r, integral_matrix x ⊤ r) : existence_claim S := by
  intro D Γ M w Ξ Y s 𝔇 β h hch
  have h_second_component_7 := hch
  obtain ⟨⟨r, Δ, z, -, h_next_component, -, eventually_near_zero⟩, ⟨hbs, ⟨m, h_house_bound_m, hm⟩, hWr⟩, ⟨⟨-, -, obtain_tuple_elem, h_congruence_subgroup⟩, -, -, h_stabilizer_15, b, hb, -⟩⟩ := hch
  obtain ⟨⟨A, -, hsA⟩, -, -, hhom, h_coeff_degree_3, kernel_nonzero, -⟩ := eventually_near_zero
  have hM3 : D.tag_of M ≤ D.tag_of 3 := obtain_tuple_elem.trans h_congruence_subgroup
  set T := 𝔇.totalDegree with hT
  set d := T - 1 with hd
  have T1 : T = d + 1 := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · rw [h0, mul_zero] at hm; simp at hm
    · omega
  have h_unit_valuation : ∀ j, modular_form_transforms D (D.tag_of 3) w (s · j) := by
    intro j
    have e : (s · j) = fun y => ∑ i, ((A j i : ℤ) : ℂ) * z y i := by
      funext y; rw [hsA y]; simp [Matrix.mulVec, dotProduct]
    rw [e]; exact automorphic_form_linear_combination (D.tag_of 3) Finset.univ (fun i => ((A j i : ℤ) : ℂ)) (fun i y => z y i) h_next_component.theta_specialization
  have obtain_last_component_2 : modular_form_transforms D (D.tag_of 3) m h := h_house_bound_m
  have hw : ∀ k, m + (w * (k + derivation_as_end D) + 1) = w * (k + d) := by
    intro k; rw [T1] at hm; simp only [mul_add, mul_one] at hm ⊢; first | omega | linarith
  have group_convolution_form : ∀ (Γ' : Subgroup (gl_int D.n)), Γ' ≤ D.tag_of 3 → ∀ i k f, modular_form_transforms D Γ' (w * k) f →
      modular_form_transforms D Γ' (w * (k + d)) (fun y => h y * commutator_x β s i k f y) := by
    intro Γ' h_step_infimum_3 i k f hf
    rw [← hw k]
    exact gev_mul Γ' (gev_subgroup _ h_step_infimum_3 obtain_last_component_2)
      ((hB D β hbs).2 Γ' h_step_infimum_3 w k s f i (fun j => gev_subgroup _ h_step_infimum_3 (h_unit_valuation j)) hf)
  have hc : derivation_leibniz_linearity_property D β := fun a f g c hf hg => ((hB D β hbs).1 a f g c hf hg).2
  let x : var_index_type D → PerfectoidData D M w := fun i => ⟨hat D 1 (s · i), hat_mem_graded_module (by rw [mul_one]; exact gev_subgroup _ hM3 (h_unit_valuation i))⟩
  let δ : var_index_type D → Derivation ℂ (PerfectoidData D M w) (PerfectoidData D M w) := fun i => derivation_on_analytic_algebra s h d hc i (group_convolution_form _ hM3 i)
  have hx : ∀ j (p : D.X × ℂ), (x j).1 p = p.2 * s p.1 j := fun j p => by simp [x, hat]
  refine ⟨x, δ, fun i => ⟨rfl, fun k r hr y hy => ?_⟩, ⟨⟨ring_is_domain_analytic_functions_and_graded_rings (field_implies_domain_property h5 D), hint D Γ M w Ξ Y s 𝔇 β h h_second_component_7 x
      fun i => rfl⟩, ⟨one_mem_graded_component_zero Γ, fun i => mem_filtered_subring_iff.2 ⟨(s · i), by rw [mul_one]; exact gev_subgroup _ h_congruence_subgroup (h_unit_valuation i), rfl⟩,
      fun j k a ha b hb => filtered_subring_mul ha hb⟩, fun s' v boolean_component_weight h0 => graded_components_independent_analytic_functions_and_graded_rings s' v boolean_component_weight h0, fun i => ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · obtain ⟨hfm, h_r_le_r_prime⟩ := (mem_graded_component_iff_hat hM3 k r).1 hr
    show extend_function_by_zero_analytic_functions_and_graded_rings (wronskian_with_derivative_row s β h d i r.1) 1 y = _
    rw [h_r_le_r_prime, wronskian_of_iterated_derivative s h d hc hfm.1.1]
    simp [extend_function_by_zero_analytic_functions_and_graded_rings, hy, hat]
  · intro k r hr
    obtain ⟨f, hf, e⟩ := mem_filtered_subring_iff.1 hr
    refine mem_filtered_subring_iff.2 ⟨_, group_convolution_form Γ h_congruence_subgroup i k f hf, ?_⟩
    show wronskian_with_derivative_row s β h d i r.1 = _
    rw [e, wronskian_of_iterated_derivative s h d hc hf.1.1]
  · apply Subtype.ext
    show wronskian_with_derivative_row s β h d i (hat D 1 (s · i)) = _
    rw [wronskian_of_iterated_derivative s h d hc (h_unit_valuation i).1.1]
    funext ⟨y, t⟩
    rw [aeval_first_component_eq_eval_analytic_functions_and_graded_rings]
    have e1 : (fun j => (x j).1 (y, t)) = fun j => t * s y j := funext fun j => hx j (y, t)
    rw [e1, homogeneous_poly_eval_scaling_analytic_functions_and_graded_rings hhom, hWr y y.2]
    simp only [hat, wronskian_unit_row_equals]
    rw [T1]; ring
  · intro l hl
    apply Subtype.ext
    show wronskian_with_derivative_row s β h d i (hat D 1 (s · l)) = _
    rw [wronskian_of_iterated_derivative s h d hc (h_unit_valuation l).1.1]
    funext ⟨y, t⟩
    simp [hat, wronskian_off_diagonal_row_zero s β hl]
  · refine ⟨by rw [← T1]; exact hhom, fun h0 => ?_, fun μ => ?_⟩
    · have hb' : b ∈ D.X := h_stabilizer_15 (Finset.mem_coe.2 hb)
      have := congrArg (fun q : PerfectoidData D M w => q.1 (⟨b, hb'⟩, 1)) h0
      simp only [aeval_first_component_eq_eval_analytic_functions_and_graded_rings, hx, one_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at this
      exact kernel_nonzero b hb this
    · exact Subalgebra.mem_toSubring.2 ((mem_integralClosure_iff ℤ ℂ).2 (h_coeff_degree_3 μ).1)

theorem homogeneous_polynomial_eval_vanishes {D : data_bundle_almost_complex_lattice_automorphic} {M w : ℕ} {κ : Type} [Fintype κ] {k : ℕ} (P : Polynomial (MvPolynomial κ ℂ))
    (hP : ∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) (a : vec_2 D.n ℝ → ℂ) (sign_form : vec_2 D.n ℝ → κ → ℂ)
    (hrel : ∀ y ∈ D.X, P.eval₂ (eval (sign_form y)) (a y) = 0) (B : κ → PerfectoidData D M w)
    (hB : ∀ j (p : D.X × ℂ), (B j).1 p = p.2 * sign_form p.1 j) (a' : PerfectoidData D M w) (ha : ∀ p, a'.1 p = p.2 ^ k * a p.1) :
    P.eval₂ (aeval B : MvPolynomial κ ℂ →ₐ[ℂ] PerfectoidData D M w).toRingHom a' = 0 := by
  apply Subtype.ext
  funext ⟨y, t⟩
  let ψ : PerfectoidData D M w →+* ℂ := (evaluation_equivariance (M := M) (w := w) y t).toRingHom
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ r : PerfectoidData D M w, r.1 (y, t) = ψ r := fun r => rfl
  rw [homogeneous_form_eval_diophantine_approximation_main_2, homogeneous_form_eval_diophantine_approximation_main_2 0, map_zero, Polynomial.hom_eval₂]
  have hc : ψ.comp (aeval B : MvPolynomial κ ℂ →ₐ[ℂ] PerfectoidData D M w).toRingHom =
      eval (fun j => t * sign_form y j) := by
    refine RingHom.ext fun q => ?_
    show (aeval B q : PerfectoidData D M w).1 (y, t) = _
    rw [aeval_first_component_eq_eval_analytic_functions_and_graded_rings]
    have hBf : (fun j => (B j).1 (y, t)) = fun j => t * sign_form y j := funext fun j => hB j (y, t)
    rw [hBf]
  rw [hc, ← homogeneous_form_eval_diophantine_approximation_main_2 a', ha, Polynomial.eval₂_eq_sum_range]
  have e := hrel y y.2
  rw [Polynomial.eval₂_eq_sum_range] at e
  calc ∑ m ∈ Finset.range (P.natDegree + 1), eval (fun j => t * sign_form y j) (P.coeff m) * (t ^ k * a y) ^ m
      = t ^ (P.natDegree * k) * ∑ m ∈ Finset.range (P.natDegree + 1), eval (sign_form y) (P.coeff m) * a y ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' : m ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
        rw [homogeneous_poly_eval_scaling_analytic_functions_and_graded_rings (hP m), mul_pow, ← pow_mul]
        have : P.natDegree * k = (P.natDegree - m) * k + k * m := by
          rw [mul_comm k m, ← add_mul, Nat.sub_add_cancel hm']
        rw [this, pow_add]; ring
    _ = 0 := by rw [e, mul_zero]

theorem universal_inductive_step : ∀ (D : data_bundle_almost_complex_lattice_automorphic) Γ M w Ξ Y s 𝔇 β h, matrix_inverse_data S D Γ M w Ξ Y s 𝔇 β h → ∀ x : var_index_type D → PerfectoidData D M w,
    (∀ i, (x i).1 = hat D 1 (s · i)) → ∀ r, integral_matrix x ⊤ r := by
  intro D Γ M w Ξ Y s 𝔇 β h hch x hx0
  obtain ⟨⟨height_zero_real, Δ, z, -, h_next_component, -, eventually_near_zero⟩, -, ⟨⟨M0, -, obtain_tuple_elem, h_congruence_subgroup⟩, -⟩⟩ := hch
  obtain ⟨-, ⟨indicator_vec, generator_difference_bound, -, hdom⟩, -⟩ := eventually_near_zero
  have hM3 : D.tag_of M ≤ D.tag_of 3 := obtain_tuple_elem.trans h_congruence_subgroup
  have hx : ∀ j (p : D.X × ℂ), (x j).1 p = p.2 * s p.1 j := fun j p => by rw [hx0]; simp [hat]
  letI : Algebra (MvPolynomial (var_index_type D) (⊤ : Subring ℂ)) (PerfectoidData D M w) := (eval2_hom_from_subring x ⊤).toAlgebra
  have hC : ∀ c : ℂ, algebraMap ℂ (PerfectoidData D M w) c =
      algebraMap (MvPolynomial (var_index_type D) (⊤ : Subring ℂ)) (PerfectoidData D M w) (C ⟨c, Subring.mem_top c⟩) := by
    intro c; show _ = eval2_hom_from_subring x ⊤ _; simp [eval2_hom_from_subring]
  have h_coeff_bound_12 : ∀ c : ℂ, IsIntegral (MvPolynomial (var_index_type D) (⊤ : Subring ℂ)) (algebraMap ℂ (PerfectoidData D M w) c) := fun c => by
    rw [hC]; exact isIntegral_algebraMap
  let e : ℂ →+* (⊤ : Subring ℂ) := (RingHom.id ℂ).codRestrict ⊤ fun c => Subring.mem_top c
  have he : ∀ c, ((e c : (⊤ : Subring ℂ)) : ℂ) = c := fun c => rfl
  have eval2_eq_upper_half : (eval2_hom_from_subring x ⊤).comp (MvPolynomial.map e) =
      (aeval x : MvPolynomial (var_index_type D) ℂ →ₐ[ℂ] PerfectoidData D M w).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [eval2_hom_from_subring, he]
    · intro i; simp [eval2_hom_from_subring]
  let Z : Fin height_zero_real → PerfectoidData D M w := fun i =>
    ⟨hat D 1 (z · i), hat_mem_graded_module (by rw [mul_one]; exact gev_subgroup _ hM3 (h_next_component.theta_specialization i))⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ j (p : D.X × ℂ), (Z j).1 p = p.2 * z p.1 j := fun j p => by simp [Z, hat]
  have h_char_eval : ∀ i, IsIntegral (MvPolynomial (var_index_type D) (⊤ : Subring ℂ)) (Z i) := by
    intro i
    obtain ⟨Q, h_witness_exists_2, log_height_bound_5, h_one_le_gr, -⟩ := hdom i
    have e0 := homogeneous_polynomial_eval_vanishes Q (fun m => (log_height_bound_5 m).1) (fun y => indicator_vec * z y i) s h_one_le_gr x hx (indicator_vec • Z i)
      (fun p => by simp [one_point_weighted_sum_probabilistic_independence_bounds]; try ring)
    have hI : IsIntegral (MvPolynomial (var_index_type D) (⊤ : Subring ℂ)) (indicator_vec • Z i) := by
      refine ⟨Q.map (MvPolynomial.map e), h_witness_exists_2.map _, ?_⟩
      rw [Polynomial.eval₂_map,
        show algebraMap (MvPolynomial (var_index_type D) (⊤ : Subring ℂ)) (PerfectoidData D M w) = eval2_hom_from_subring x ⊤ from rfl, eval2_eq_upper_half]
      exact e0
    have e : Z i = algebraMap ℂ (PerfectoidData D M w) indicator_vec⁻¹ * (indicator_vec • Z i) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ generator_difference_bound, one_smul]
    rw [e]; exact (h_coeff_bound_12 _).mul hI
  let degree_bound_from_log_prime := Algebra.adjoin (MvPolynomial (var_index_type D) (⊤ : Subring ℂ)) (Set.range Z)
  haveI : Algebra.IsIntegral (MvPolynomial (var_index_type D) (⊤ : Subring ℂ)) degree_bound_from_log_prime :=
    Algebra.IsIntegral.adjoin (by rintro _ ⟨i, rfl⟩; exact h_char_eval i)
  have s_in_sublattice : ∀ q : MvPolynomial (Fin height_zero_real) ℂ, aeval Z q ∈ degree_bound_from_log_prime := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C, hC]; exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p j hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (Algebra.subset_adjoin ⟨j, rfl⟩)
  have hgen : ∀ k f (hf : D.symplectic_change_of_basis M (w * k) f),
      IsIntegral (MvPolynomial (var_index_type D) (⊤ : Subring ℂ)) (⟨hat D k f, hat_mem_graded_module hf⟩ : PerfectoidData D M w) := by
    intro k f hf
    obtain ⟨P, p_eq_maximal_ideal, h_nonvanishing_8, h_t_2⟩ := h_next_component.int M k f M0 hf
    have e0 := homogeneous_polynomial_eval_vanishes P (fun m => (h_nonvanishing_8 m).1) f z h_t_2 Z one_point_weighted_sum_probabilistic_independence_bounds ⟨hat D k f, hat_mem_graded_module hf⟩ (fun p => rfl)
    let φ : MvPolynomial (Fin height_zero_real) ℂ →+* degree_bound_from_log_prime :=
      (aeval Z : MvPolynomial (Fin height_zero_real) ℂ →ₐ[ℂ] PerfectoidData D M w).toRingHom.codRestrict degree_bound_from_log_prime s_in_sublattice
    have hI : IsIntegral degree_bound_from_log_prime (⟨hat D k f, hat_mem_graded_module hf⟩ : PerfectoidData D M w) := by
      refine ⟨P.map φ, p_eq_maximal_ideal.map _, ?_⟩
      rw [Polynomial.eval₂_map, show (algebraMap degree_bound_from_log_prime (PerfectoidData D M w)).comp φ =
        (aeval Z : MvPolynomial (Fin height_zero_real) ℂ →ₐ[ℂ] PerfectoidData D M w).toRingHom from RingHom.ext fun q => rfl]
      exact e0
    exact isIntegral_trans _ hI
  have key : ∀ (F : D.X × ℂ → ℂ) (hF : F ∈ PerfectoidData D M w),
      IsIntegral (MvPolynomial (var_index_type D) (⊤ : Subring ℂ)) (⟨F, hF⟩ : PerfectoidData D M w) := by
    intro F hF
    unfold PerfectoidData at hF
    induction hF using Algebra.adjoin_induction with
    | mem u hu =>
      obtain ⟨k, f, hf, rfl⟩ := hu
      exact hgen k f hf
    | algebraMap c => exact h_coeff_bound_12 c
    | add u v _ _ hu boolean_component_weight => exact hu.add boolean_component_weight
    | mul u v _ _ hu boolean_component_weight => exact hu.mul boolean_component_weight
  intro r
  exact key r.1 r.2

theorem main_result_with_hB (h5 : F.gram_matrix_determinant) (hB : derivative_properties) : existence_claim S := main_result_from_inductive_hypothesis S h5 hB (universal_inductive_step S)

theorem main_result_with_h5_only (h5 : F.gram_matrix_determinant) : existence_claim S := main_result_with_hB S h5 main_result_unconditional_analytic_functions_and_graded_rings

end almost_complex_lattice_automorphic.analytic_functions_and_graded_rings
