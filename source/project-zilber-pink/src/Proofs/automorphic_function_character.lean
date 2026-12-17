import Proofs.shimura_motivic_growth_conditions
import Proofs.automorphic_form_structure_2
import Proofs.rational_bounded_decomposition

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.direct_sum_decomposition
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework automorphic_transfer_framework.S automorphic_transfer_framework.theta_operator_algebra automorphic_transfer_framework.analytic_coordinate_subalgebra automorphic_transfer_framework.augmented_filter_structure MvPolynomial
open theta_series_lie_algebra (at_5 real_cast_bound_at_level)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up integer_cast_bound_at_level)
variable {n : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {χ χ' : vec_2 n ℚ} {φ φ' : vec_2 n ℂ → ℂ} {Γ : Subgroup (gl_int n)}

theorem separating_extension {δ V} (h : V ⊆ affine_set D μ₀) (k : ∀ μ ∈ affine_set D μ₀, μ ∉ V → ∃ F ∈ approximation_class_diophantine_approximation_bounds_8 D μ₀ Γ δ, F μ ≠ 0 ∧ ∀ ν ∈ V, F ν = 0) :
    involutive_structure D μ₀ Γ δ V := ⟨{F ∈ approximation_class_diophantine_approximation_bounds_8 D μ₀ Γ δ | ∀ ν ∈ V, F ν = 0}, fun _ => And.left, Set.ext fun μ =>
  ⟨fun m => ⟨h m, fun _ p => p.2 μ m⟩, fun m => by_contra fun c => let ⟨F, a, b, d⟩ := k μ m.1 c; b (m.2 F ⟨a, d⟩)⟩⟩
structure automorphic_function_with_character (D : theta_structure_torus_fourier_theta_series n) (μ₀ : vec_2 n ℂ) (χ : vec_2 n ℚ) (φ : vec_2 n ℂ → ℂ) : Prop where
  ho : ∃ f : period_domain_seminorm_axiom_bundle D μ₀ → ℂ, ∀ μ F, matrix_factorization_of_submodule D μ₀ μ F → AnalyticAt ℂ f F ∧ f F = φ μ
  fintype_index : ∀ s ∈ G D ℂ 2, ∀ μ ∈ affine_set D μ₀, φ ((1 + ad D.L ℂ (-s)) *ᵥ μ) = theta_series_lie_algebra.exp_decay_factor (bounded_of_le ℂ χ ⬝ᵥ s) * φ μ
theorem automorphic_function_with_character.mul (h : automorphic_function_with_character D μ₀ χ φ) (h' : automorphic_function_with_character D μ₀ χ' φ') : automorphic_function_with_character D μ₀ (χ + χ') fun μ => φ μ * φ' μ :=
  ⟨h.ho.elim fun f p => h'.ho.elim fun f' q => ⟨f * f', fun μ F m => ⟨(p μ F m).1.mul (q μ F m).1,
    congrArg₂ (· * ·) (p μ F m).2 (q μ F m).2⟩⟩, fun s a μ m => by
      rw [h.fintype_index s a μ m, h'.fintype_index s a μ m, show bounded_of_le ℂ (χ + χ') = bounded_of_le ℂ χ + bounded_of_le ℂ χ' from funext fun _ => Rat.cast_add _ _, add_dotProduct,
        theta_series_lie_algebra.exp_decay_factor, theta_series_lie_algebra.exp_decay_factor, theta_series_lie_algebra.exp_decay_factor, mul_add, Complex.exp_add, mul_mul_mul_comm]⟩
def bounded_rational_scaling (w i : ℕ) (χ : vec_2 n ℚ) : Prop := ∀ k, ∃ z : ℤ, z.natAbs ≤ i * (w * w.factorial) ∧ χ k = z / (w.factorial : ℕ)
theorem zero_character_bounded_denominator (w i : ℕ) : bounded_rational_scaling w i (0 : vec_2 n ℚ) := fun _ => ⟨0, Nat.zero_le _, by simp⟩
theorem integral_valued_implies_bounded_denominator {w : ℕ} (h : ∀ k, fast_growing_bounds_algebraic.rational_bounded_by w (χ k)) : bounded_rational_scaling w 1 χ := fun k => by
  obtain ⟨a, d, p, d0, q, e⟩ := fast_growing_bounds_algebraic.B.bounded_iff_rat_decomposition.1 (h k)
  obtain ⟨c, b⟩ := Nat.dvd_factorial d0 q
  have c0 : c ≠ 0 := right_ne_zero_of_mul (b ▸ w.factorial_ne_zero)
  refine ⟨a * c, by
    rw [Int.natAbs_mul, Int.natAbs_natCast, one_mul]; exact Nat.mul_le_mul p (b ▸ Nat.le_mul_of_pos_left c d0), ?_⟩
  rw [e, b, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 c0)]
section
variable {κ κ' : Type} [Fintype κ] [Fintype κ'] (D μ₀) (u : vec_2 n ℂ → κ → ℂ) (v : vec_2 n ℂ → κ' → ℂ) (w : ℕ)
structure bounded_degree_condition_witness_weighted_valuation (i j : ℕ) (χ : vec_2 n ℚ) (φ : vec_2 n ℂ → ℂ) : Prop where
  transformed_cubic : automorphic_function_with_character D μ₀ χ φ
  ht : bounded_rational_scaling w i χ
  law : ∀ μ μ' (s s' : ℂ), u μ = s • u μ' → v μ = s' • v μ' → φ μ = s ^ i * s' ^ j * φ μ'
  extract_witness_from_existential_bounded_field_degree_framework : ∃ C : ℝ, 0 ≤ C ∧ ∀ μ, ‖φ μ‖ ≤ C * ‖u μ‖ ^ i * ‖v μ‖ ^ j
variable {D μ₀ u v w} {i j i' j' k : ℕ} {ι : Type}
theorem bounded_degree_condition_witness_weighted_valuation.c (c : ℂ) : bounded_degree_condition_witness_weighted_valuation D μ₀ u v w 0 0 0 fun _ => c :=
  ⟨⟨(hypothesis_structure_nonzero_weights.c c).ho, (hypothesis_structure_nonzero_weights.c c).fintype_index⟩, zero_character_bounded_denominator w 0, fun _ _ _ _ _ _ => by simp, ‖c‖, norm_nonneg c, fun _ => by simp⟩
theorem bounded_degree_condition_witness_weighted_valuation.mul (h : bounded_degree_condition_witness_weighted_valuation D μ₀ u v w i j χ φ) (h' : bounded_degree_condition_witness_weighted_valuation D μ₀ u v w i' j' χ' φ') :
    bounded_degree_condition_witness_weighted_valuation D μ₀ u v w (i + i') (j + j') (χ + χ') fun μ => φ μ * φ' μ := by
  obtain ⟨C, p, b⟩ := h.extract_witness_from_existential_bounded_field_degree_framework
  obtain ⟨C', p', b'⟩ := h'.extract_witness_from_existential_bounded_field_degree_framework
  refine ⟨h.transformed_cubic.mul h'.transformed_cubic, fun k => ?_, fun μ μ' s s' x y => by rw [h.law μ μ' s s' x y, h'.law μ μ' s s' x y]; ring, C * C',
    mul_nonneg p p', fun μ => (norm_mul_le _ _).trans ((mul_le_mul (b μ) (b' μ) (norm_nonneg _) (by positivity)).trans_eq (by ring))⟩
  obtain ⟨z, x, y⟩ := h.ht k
  obtain ⟨z', x', y'⟩ := h'.ht k
  exact ⟨z + z', (Int.natAbs_add_le _ _).trans ((add_le_add x x').trans_eq (add_mul _ _ _).symm), by
    rw [Pi.add_apply, y, y', Int.cast_add, add_div]⟩
theorem bounded_degree_condition_witness_weighted_valuation.pow (h : bounded_degree_condition_witness_weighted_valuation D μ₀ u v w i j χ φ) (k : ℕ) : bounded_degree_condition_witness_weighted_valuation D μ₀ u v w (k * i) (k * j) (k • χ) fun μ => φ μ ^ k := by
  induction k with
  | zero => simpa using bounded_degree_condition_witness_weighted_valuation.c 1
  | succ k integrable_fderiv_smul => simpa only [pow_succ, succ_nsmul, Nat.succ_mul] using integrable_fderiv_smul.mul h
theorem bounded_degree_condition_witness_weighted_valuation.height_sum_le_bounded_arithmetic_instances_3 (q : bounded_rational_scaling w i χ) (t : Finset ι) {φ : ι → vec_2 n ℂ → ℂ} (h : ∀ x ∈ t, bounded_degree_condition_witness_weighted_valuation D μ₀ u v w i j χ (φ x)) :
    bounded_degree_condition_witness_weighted_valuation D μ₀ u v w i j χ fun μ => ∑ x ∈ t, φ x μ :=
  Finset.sum_fn t φ ▸ Finset.sum_induction φ (bounded_degree_condition_witness_weighted_valuation D μ₀ u v w i j χ) (fun _ _ h h' => ⟨⟨h.transformed_cubic.ho.elim fun f p => h'.transformed_cubic.ho.elim fun f' q =>
    ⟨f + f', fun μ F m => ⟨(p μ F m).1.add (q μ F m).1, congrArg₂ (· + ·) (p μ F m).2 (q μ F m).2⟩⟩,
      fun s a μ m => by rw [Pi.add_apply, h.transformed_cubic.fintype_index s a μ m, h'.transformed_cubic.fintype_index s a μ m, Pi.add_apply, mul_add]⟩, q,
      fun μ μ' s s' x y => by rw [Pi.add_apply, h.law μ μ' s s' x y, h'.law μ μ' s s' x y, Pi.add_apply, mul_add],
      h.extract_witness_from_existential_bounded_field_degree_framework.elim fun C b => h'.extract_witness_from_existential_bounded_field_degree_framework.elim fun C' b' => ⟨C + C', add_nonneg b.1 b'.1, fun μ =>
        (norm_add_le_of_le (b.2 μ) (b'.2 μ)).trans_eq (by ring)⟩⟩)
    ⟨⟨(hypothesis_structure_nonzero_weights.c 0).ho, fun _ _ _ _ => (mul_zero _).symm⟩, q, fun _ _ _ _ _ _ => (mul_zero _).symm, 0, le_rfl, fun _ => by simp⟩ h
variable {χ : ι → vec_2 n ℚ} {φ : ι → vec_2 n ℂ → ℂ} (h : ∀ x, bounded_degree_condition_witness_weighted_valuation D μ₀ u v w i j (χ x) (φ x))
include h
theorem bounded_degree_condition_witness_weighted_valuation.monomial_two_var (β : ι → ℕ) (t : Finset ι) :
    bounded_degree_condition_witness_weighted_valuation D μ₀ u v w ((∑ x ∈ t, β x) * i) ((∑ x ∈ t, β x) * j) (∑ x ∈ t, β x • χ x) fun μ => ∏ x ∈ t, φ x μ ^ β x := by
  induction t using Finset.cons_induction with
  | empty => simpa using bounded_degree_condition_witness_weighted_valuation.c 1
  | cons x t _ ih => simpa only [Finset.sum_cons, Finset.prod_cons, add_mul] using ((h x).pow _).mul ih
theorem bounded_degree_condition_witness_weighted_valuation.cutoff_function_def {P : MvPolynomial ι ℂ} (hP : P.IsHomogeneous k) {β} (m : β ∈ P.support) : bounded_degree_condition_witness_weighted_valuation D μ₀ u v w (k * i) (k * j)
    (∑ x ∈ β.support, β x • χ x) fun μ => P.coeff β * ∏ x ∈ β.support, φ x μ ^ β x := by
  simpa only [zero_add, ← hP.degree_eq_sum_deg_support m] using (bounded_degree_condition_witness_weighted_valuation.c _).mul (bounded_degree_condition_witness_weighted_valuation.monomial_two_var h β β.support)
theorem bounded_degree_condition_witness_weighted_valuation.box_sum_over_finite_set {P : MvPolynomial ι ℂ} (hP : P.IsHomogeneous k) (h' : bounded_degree_condition_witness_weighted_valuation D μ₀ u v w i' j' χ' φ') :
    ∃ (s : Finset (vec_2 n ℚ)) (ψ : vec_2 n ℚ → vec_2 n ℂ → ℂ), (∀ c ∈ s, bounded_degree_condition_witness_weighted_valuation D μ₀ u v w (k * i + i') (k * j + j') c (ψ c)) ∧
      ∀ μ, ∑ c ∈ s, ψ c μ = eval (φ · μ) P * φ' μ := by
  classical
  let f := fun β : ι →₀ ℕ => ∑ x ∈ β.support, β x • χ x + χ'
  refine ⟨P.support.image f, fun c μ => ∑ β ∈ P.support.filter (f · = c), (P.coeff β * ∏ x ∈ β.support, φ x μ ^ β x) * φ' μ,
    Finset.forall_mem_image.2 fun β m => .height_sum_le_bounded_arithmetic_instances_3 ((bounded_degree_condition_witness_weighted_valuation.cutoff_function_def h hP m).mul h').ht _ fun β' m' => ?_, fun μ => by
      rw [Finset.sum_fiberwise_of_maps_to fun β m => Finset.mem_image_of_mem f m, eval_eq, Finset.sum_mul]⟩
  exact (congrArg (bounded_degree_condition_witness_weighted_valuation D μ₀ u v w _ _ · _) (Finset.mem_filter.1 m').2).mp ((bounded_degree_condition_witness_weighted_valuation.cutoff_function_def h hP (Finset.mem_filter.1 m').1).mul h')
end
theorem implies_variant {k f} (h : modular_form_structure D μ₀ Γ k χ f) : modular_form_structure D.bot_2 μ₀ Γ k χ f := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem mv_polynomial_analytic {a b : Type} [Fintype a] [Fintype b] (s : MvPolynomial (a × b) ℂ) (F : a → b → ℂ) :
    AnalyticAt ℂ (fun F : a → b → ℂ => e2_matrix_product s (of F)) F := by
  simpa only [e2_matrix_product, coe_aeval_eq_eval, aeval_eq_eval, of_apply] using AnalyticAt.aeval_mvPolynomial (f := fun (F : a → b → ℂ) (i : a × b) => F i.1 i.2)
    (fun i => ((ContinuousLinearMap.proj i.2).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => b → ℂ) i.1)).analyticAt F) s
theorem for_rationals {y z : ℝ} (h : y ^ 2 ≤ z) : y ≤ 1 + z := by nlinarith [sq_nonneg (y - 1), sq_nonneg y]
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (property_N : structural_axioms) (h₀ : μ₀ ∈ special_mu_set D) {g r : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲)
include a property_N h₀
include x in
theorem eval_sigma_snd_under_condition {θ} (h : B.D.smooth_decay_condition θ) : automorphic_function_with_character D μ₀ 0 fun μ => θ (e.σ μ).2 := by
  obtain ⟨ψ, p, q⟩ := ((x.frame_topology_imply_algebra_automorphic_forms_approximation_3 B.D).2.1 θ h).2.1
  refine ⟨jet_implies (fun k => (construction_under_conditions e a.G.f.complexification_tensor_lift a.l.seminorm_axioms_2 a.l.complex_conjugation_axioms_2 property_N h₀ x.ch x.aut).2 (LinearMap.proj k)) fun μ m =>
    ⟨p _ ⟨_, (scaled_y0 e m).2.1, rfl⟩, (q _ (scaled_y0 e m).2.1).symm⟩, fun s h μ m => ?_⟩
  rw [(shift e a.G.f.complexification_tensor_lift a.l.seminorm_axioms_2 a.l.complex_conjugation_axioms_2 property_N h₀ m ((G D ℂ 2).neg_mem h)).1, trivial_character_gives_one, one_mul]
end diophantine_approximation_bounds_7.direct_sum_decomposition
