import Proofs.bounded_function_subring_power_series
import Proofs.height_bound_quadratic_forms

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework_2.gaussian_theta_transformations multivariable_power_series_bounds

open private shifted_nat_abs_squared_finsupp natAbs_le_degree_of_shifted_finsupp exponential_term_rewrite_identity from Proofs.height_bound_quadratic_forms

variable {g M : ℕ} {O : Subring ℂ}

private theorem summable_series_in_function_space {σ Λ : Type} [Fintype σ] {H : Set (σ → ℂ)} {c : Λ → ℂ} {n : Λ → σ →₀ ℕ}
    (hc : ∀ l, c l ∈ O) (hn : ∀ d, ∃ s : Finset Λ, ∀ l, n l = d → l ∈ s)
    (hs : ∀ ξ ∈ H, Summable fun l => c l * multivariable_exponential_character (n l) ξ) :
    (fun ξ => ∑' l, c l * multivariable_exponential_character (n l) ξ) ∈ bounded_function_subring O H := by
  choose s hmem using hn
  have hi : ∀ d, Function.Injective fun x : {l // n l = d} => (⟨x.1, hmem d x.1 x.2⟩ : s d) :=
    fun d x y h => Subtype.ext (congrArg (fun z : s d => z.1) h)
  have : ∀ d, Fintype {l // n l = d} := fun d => @Fintype.ofFinite _ (Finite.of_injective _ (hi d))
  refine ⟨fun d => ∑ x : {l // n l = d}, c x, fun d => sum_mem fun x _ => hc x.1, fun ξ hξ => ?_⟩
  refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 (hs ξ hξ).hasSum).sigma fun d => ?_
  convert hasSum_fintype _ using 1
  change (∑ x : {l // n l = d}, c x) * _ = _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by simp [x.2]

private theorem root_of_unity_inner_product (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) (l : Fin g → ℤ) :
    ex ((fun i => 2 * (l i : ℂ) + (scaled_y0 b).1 i) ⬝ᵥ cast_to_complex (scaled_y0 b).2) ^ (4 * M ^ 2) = 1 := by
  rw [ex, dotProduct, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I (2 * ((2 * l i * M + (b.1 i : ℕ)) * (b.2 i : ℕ)))]
  congr 1
  simp only [scaled_y0, cast_to_complex]
  push_cast
  field_simp
  ring

variable (hO : ∀ z : ℂ, z ^ (4 * M ^ 2) = 1 → z ∈ O)

include hO

private theorem conditional_function_in_space (e : Bool) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) (t : extended_index_type_matrix_quadratic_forms_3 g) {c : ℂ}
    (hw : ∀ x : Fin g → ℂ, (∀ i, M * x i ∈ O) → c * basis_expansion_function e x t ∈ O) :
    (fun ξ => (if e then multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ else 1) *
        (c * theta_series_term_matrix_quadratic_forms e (construct_lattice_from_symmetric_data M ξ).1 (if e then (construct_lattice_from_symmetric_data M ξ).2 else 0) (scaled_y0 b) t)) ∈
      bounded_function_subring O {ξ | symmetric_positive_definite_imaginary (construct_lattice_from_symmetric_data M ξ).1} := by
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  have ratio_le_sum_cross : ∀ l i, (M : ℂ) * prepend_relation (scaled_y0 b) l i = v l i := fun l i => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp only [prepend_relation, scaled_y0, v]
    push_cast
    field_simp
  have log_height_bound_2 : ∀ ξ l, c * basis_expansion_function e (prepend_relation (scaled_y0 b) l) t *
      ex ((fun i => 2 * (l i : ℂ) + (scaled_y0 b).1 i) ⬝ᵥ cast_to_complex (scaled_y0 b).2) *
        multivariable_exponential_character (shifted_nat_abs_squared_finsupp (if e then M else 0) (v l)) ξ =
      (if e then multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ else 1) * (c * (basis_expansion_function e (prepend_relation (scaled_y0 b) l) t *
        (ex (2 * (prepend_relation (scaled_y0 b) l ⬝ᵥ if e then (construct_lattice_from_symmetric_data M ξ).2 else 0)) *
          term (construct_lattice_from_symmetric_data M ξ).1 (scaled_y0 b) l))) := fun ξ l => by
    rw [mul_assoc, ← exponential_term_rewrite_identity e b (ratio_le_sum_cross l)]
    ring
  simp only [theta_series_term_matrix_quadratic_forms, ← tsum_mul_left, ← log_height_bound_2]
  refine summable_series_in_function_space (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · exact mul_mem (hw _ fun i => ratio_le_sum_cross l i ▸ intCast_mem O _) (hO _ (root_of_unity_inner_product b l))
  · obtain ⟨s, -, hl⟩ := bounded_integer_finiteness b d.degree
    exact ⟨s, fun l e => hl l fun i => e ▸ natAbs_le_degree_of_shifted_finsupp _ (v l) i⟩
  · simp only [log_height_bound_2]
    exact ((theta_term_summable_matrix_quadratic_forms hξ.2 e _ (scaled_y0 b) t).of_norm.mul_left _).mul_left _

private theorem isogeny_structure.right_case_function_in_space (s : isogeny_structure g M) (r : doubled_state_space g M) (t : extended_index_type_matrix_quadratic_forms_3 g) {c : ℂ}
    (hw : ∀ x : Fin g → ℂ, (∀ i, M * x i ∈ O) → c * basis_expansion_function r.isRight x t ∈ O) :
    (fun ξ => (if r.isRight then multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ else 1) * (c * s.row_at_label (construct_lattice_from_symmetric_data M ξ) r t)) ∈
      bounded_function_subring O {ξ | symmetric_positive_definite_imaginary (construct_lattice_from_symmetric_data M ξ).1} := by
  have h (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) : s.phase r * bilinear_form_evaluation_matrix_quadratic_forms b ∈ O := mul_mem (hO _ (s.root_of_unity_inner_product r))
    (hO _ (by rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, root_of_unity_order_bound_matrix_quadratic_forms, one_pow]))
  cases r with
  | inl b =>
    refine bounded_function_subring_congruence (mul_mem (constant_function_in_subring_multivariable_power_series_bounds (h (s.left b)))
      (conditional_function_in_space hO false (s.left b) t hw)) fun ξ hξ => ?_
    simp only [row_at_label, Sum.map_inl, theta_inl_evaluation hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inl, Bool.false_eq_true,
      ite_false, Pi.mul_apply]
    ring
  | inr b =>
    refine bounded_function_subring_congruence (mul_mem (constant_function_in_subring_multivariable_power_series_bounds (h (s.right b)))
      (conditional_function_in_space hO true (s.right b) t hw)) fun ξ hξ => ?_
    simp only [row_at_label, Sum.map_inr, theta_inr_evaluation hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inr, ite_true,
      Pi.mul_apply]
    ring

theorem isogeny_structure.kappa_in_R (s : isogeny_structure g M) (r : doubled_state_space g M) (e : Bool) :
    (fun ξ => (if r.isRight then multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ else 1) *
      s.row_at_label (construct_lattice_from_symmetric_data M ξ) r (.inl (.inl e))) ∈ bounded_function_subring O {ξ | symmetric_positive_definite_imaginary (construct_lattice_from_symmetric_data M ξ).1} := by
  have key := s.right_case_function_in_space hO r (.inl (.inl e)) (c := 1) fun _ _ => by
    simp only [basis_expansion_function, one_mul]
    split_ifs
    exacts [one_mem _, zero_mem _]
  simpa only [one_mul] using key

private theorem isogeny_structure.scaled_function_in_space (s : isogeny_structure g M) (r : doubled_state_space g M) (t : extended_index_type_matrix_quadratic_forms_3 g) :
    (fun ξ => (if r.isRight then multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ else 1) *
      (M ^ 2 * s.row_at_label (construct_lattice_from_symmetric_data M ξ) r t)) ∈ bounded_function_subring O {ξ | symmetric_positive_definite_imaginary (construct_lattice_from_symmetric_data M ξ).1} := by
  refine s.right_case_function_in_space hO r t fun x h => ?_
  rcases t with (e | j) | q <;> simp only [basis_expansion_function]
  · refine mul_mem (pow_mem (natCast_mem O M) 2) ?_
    split_ifs
    exacts [one_mem _, zero_mem _]
  · split_ifs
    · rw [sq, mul_assoc]
      exact mul_mem (natCast_mem O M) (h j)
    · exact mul_mem (pow_mem (natCast_mem O M) 2) (zero_mem _)
  · rw [sq, mul_mul_mul_comm]
    exact mul_mem (h _) (h _)

theorem isogeny_structure.det_of_subfield_matrix (s : isogeny_structure g M) {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → doubled_state_space g M) (u : ι → extended_index_type_matrix_quadratic_forms_3 g) :
    (fun ξ => multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ ^ (4 * (Finset.univ.filter fun i => (f i).isRight).card) *
      ((M ^ (8 * Fintype.card ι) : ℕ) * (of fun i j => s.row_at_label (construct_lattice_from_symmetric_data M ξ) (f i) (u j)).det ^ 4)) ∈
        bounded_function_subring O {ξ | symmetric_positive_definite_imaginary (construct_lattice_from_symmetric_data M ξ).1} := by
  have det_bound_divisibility : (fun ξ => (of fun i j => (if (f i).isRight then multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ else 1) *
      (M ^ 2 * s.row_at_label (construct_lattice_from_symmetric_data M ξ) (f i) (u j))).det) ∈ bounded_function_subring O {ξ | symmetric_positive_definite_imaginary (construct_lattice_from_symmetric_data M ξ).1} :=
    bounded_function_subring_congruence (sum_mem (t := Finset.univ) fun (p : Equiv.Perm ι) _ => mul_mem
      (constant_function_in_subring_multivariable_power_series_bounds (intCast_mem O (Equiv.Perm.sign p)))
      (prod_mem (t := Finset.univ) fun i _ => s.scaled_function_in_space hO (f (p i)) (u i))) fun ξ _ => by
        simp only [det_apply', Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, of_apply]
  refine bounded_function_subring_congruence (pow_mem det_bound_divisibility 4) fun ξ _ => ?_
  have e : (of fun i j => (M : ℂ) ^ 2 * s.row_at_label (construct_lattice_from_symmetric_data M ξ) (f i) (u j)) =
      (M : ℂ) ^ 2 • of fun i j => s.row_at_label (construct_lattice_from_symmetric_data M ξ) (f i) (u j) := rfl
  refine (congrArg (· ^ 4) (det_mul_column _ (of fun i j => (M : ℂ) ^ 2 * s.row_at_label (construct_lattice_from_symmetric_data M ξ) (f i) (u j)))).trans ?_
  rw [e, det_smul, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const]
  push_cast
  ring

end matrix_quadratic_forms_2
