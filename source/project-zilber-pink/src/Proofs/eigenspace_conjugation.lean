import Proofs.epsilon_eigenspace_support
import Proofs.semisimple_eigenspace
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.filtration_structure_filtration_weight_decomposition
open Matrix Set almost_complex_lattice_automorphic.algebraic_group_decomposition.to_real_block_matrix Filter Topology
open IsNilpotent (exp)
open E (submodule_extension_structure approx_pair_polynomial_approximation_bounds_2 theta_linear_map)
variable {n : ℕ}
section
variable {K : Type} [Field K] [CharZero K] {A A' : analytic_continuation_data n K} {B B' g ω ε T : sq_matrix n K} {h s y : vec_2 n K}
theorem ext_galois_basis {κ : Type} {W : κ → Submodule K (vec_2 n K)} (t : ⨆ k, W k = ⊤) : ∃ B B' : sq_matrix n K, B * B' = 1 ∧ ∀ b, ∃ k, B *ᵥ Pi.single b 1 ∈ W k := by
  rw [Submodule.iSup_eq_span] at t
  obtain ⟨f, f1, -, f2⟩ := Submodule.exists_fun_fin_finrank_span_eq K (⋃ k, (W k : Set (vec_2 n K)))
  have e : n = Module.finrank K (Submodule.span K (⋃ k, (W k : Set (vec_2 n K)))) := by rw [t]; simp
  obtain ⟨B', q⟩ := (linearIndependent_cols_iff_isUnit (A := (of (f ∘ Fin.cast e))ᵀ).1 (f2.comp _ (Fin.cast_injective e))).exists_right_inv
  exact ⟨_, B', q, fun b => by rw [mulVec_single_one]; exact mem_iUnion.1 (f1 (Fin.cast e b))⟩
theorem growth_from_cols (k : ∀ b, ∃ c : ℤ, T *ᵥ B *ᵥ Pi.single b 1 = (c : K) • B *ᵥ Pi.single b 1) : ∃ c, B * mk_derivative_from_leibniz K c = T * B := by
  choose c hc using k
  exact ⟨c, Matrix.ext_of_mulVec_single fun b => by rw [← mulVec_mulVec, ← mulVec_mulVec, hc, mk_derivative_from_leibniz, diagonal_mul_single_eq_smul, mulVec_smul]⟩
theorem auxiliary_element_data.ad_double_root_element (t : auxiliary_element_data T) : ∃ B B' c, B * B' = 1 ∧ B * mk_derivative_from_leibniz K c = T * B :=
  let ⟨B, B', e, k⟩ := ext_galois_basis t; let ⟨c, f⟩ := growth_from_cols fun b => (k b).imp fun _ => Module.End.mem_eigenspace_iff.1; ⟨B, B', c, e, f⟩
theorem auxiliary_element_data.gen (t : auxiliary_element_data T) {μ : K} (a : y ∈ Module.End.maxGenEigenspace T.mulVecLin μ) : ∃ c : ℤ, T *ᵥ y = (c : K) • y := by
  obtain ⟨B, B', c, e, f⟩ := t.ad_double_root_element
  obtain ⟨k, a⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 a
  obtain ⟨w, rfl⟩ : ∃ w, y = B *ᵥ w := ⟨B' *ᵥ y, by rw [mulVec_mulVec, e, one_mulVec]⟩
  have : ∀ k : ℕ, ((T.mulVecLin - μ • 1 : Module.End K _) ^ k) (B *ᵥ w) = B *ᵥ fun b => (c b - μ) ^ k * w b := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, LinearMap.sub_apply, mulVecLin_apply, mulVec_mulVec, ← f, ← mulVec_mulVec, LinearMap.smul_apply,
        Module.End.one_apply, ← mulVec_smul, ← mulVec_sub]
      congr 1; funext b
      rw [Pi.sub_apply, mk_derivative_from_leibniz, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]; ring
  have z := congrArg (B' *ᵥ ·) ((this k).symm.trans a)
  simp only [mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec, mulVec_zero] at z
  have q : ∀ b, w b ≠ 0 → (c b : K) = μ := fun b p => sub_eq_zero.1 (pow_eq_zero_iff'.1 ((mul_eq_zero.1 (congrFun z b)).resolve_right p)).1
  by_cases w_is_grade_zero : w = 0
  · exact ⟨0, by simp [w_is_grade_zero]⟩
  obtain ⟨b, p⟩ := Function.ne_iff.1 w_is_grade_zero
  exact ⟨c b, by rw [mulVec_mulVec, ← f, ← mulVec_mulVec, mem_eigenspace_iff_scalar_eigenvalue.1 (show w ∈ vector_weight_support K c {c b} from fun a r => by_contra fun t =>
    r (Int.cast_injective ((q a t).trans (q b p).symm))), mulVec_smul]⟩
theorem alternating_form_structure.invertible_conjugation_for_family (l : alternating_form_structure A) (h : vec_2 n K) : ∃ B B' : sq_matrix n K, B * B' = 1 ∧ ∀ s, quadratic_form_bound_span A h s → ∃ c, B * mk_derivative_from_leibniz K c = A s * B := by
  have hh : A h *ᵥ h = 0 := funext fun a => self_eq_neg.1 (congrFun (l.alt h h) a)
  obtain ⟨B, B', e, k⟩ := ext_galois_basis (Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo
    (fun s : {s // quadratic_form_bound_span A h s} => (A s.1).mulVecLin) (fun s t μ => Module.End.mapsTo_maxGenEigenspace_of_comm (LinearMap.ext fun v => by
      show A t.1 *ᵥ A s.1 *ᵥ v = A s.1 *ᵥ A t.1 *ᵥ v
      rw [mulVec_mulVec, mulVec_mulVec, sub_eq_zero.1 ((l.commutator_x _ _).symm.trans (by
        rw [t.2.2 s.1 (by rw [l.alt, s.2.2 h hh, neg_zero]), map_zero]))]) μ)
    fun s => eq_top_iff.2 (s.2.1.ge.trans (iSup_le fun i => le_iSup_of_le (i : K) Module.End.eigenspace_le_maxGenEigenspace)))
  exact ⟨B, B', e, fun s p => growth_from_cols fun b => let ⟨_, q⟩ := k b; p.1.gen ((Submodule.mem_iInf _).1 q ⟨s, p⟩)⟩
def matrix_conjugate (e : B * B' = 1) : sq_matrix n K →+* sq_matrix n K where
  toFun g := B' * g * B
  map_one' := by rw [mul_one, mul_eq_one_comm.1 e]
  map_mul' a b := by rw [mul_assoc (B' * a), ← mul_assoc B, ← mul_assoc B, e, one_mul, mul_assoc, mul_assoc, mul_assoc]
  map_zero' := by simp
  map_add' a b := by rw [mul_add, add_mul]
section
variable {e : B * B' = 1}
theorem conj_ring_equiv_apply (g) : matrix_conjugate e g = B' * g * B := rfl
theorem conj_equiv_matvec_apply (g y) : matrix_conjugate e g *ᵥ B' *ᵥ y = B' *ᵥ g *ᵥ y := by rw [conj_ring_equiv_apply, mulVec_mulVec, mul_assoc, e, mul_one, mulVec_mulVec]
theorem ad_action_mul {e' : B' * B = 1} (g) : matrix_conjugate e' (matrix_conjugate e g) = g := by rw [conj_ring_equiv_apply, conj_ring_equiv_apply, ← mul_assoc, ← mul_assoc, e, one_mul, mul_assoc, e, mul_one]
variable (e)
include e
theorem conjugate_sandwich_eq_id (y : vec_2 n K) : B *ᵥ B' *ᵥ y = y := by rw [mulVec_mulVec, e, one_mulVec]
theorem surjectivity_alpha (x : vec_2 n K) : ∃ y, x = B' *ᵥ y := ⟨_, (conjugate_sandwich_eq_id (mul_eq_one_comm.1 e) x).symm⟩
theorem inj {y' : vec_2 n K} (z : B' *ᵥ y = B' *ᵥ y') : y = y' := by rw [← conjugate_sandwich_eq_id e y, z, conjugate_sandwich_eq_id e]
theorem B'_matvec_ker_trivial (z : B' *ᵥ y = 0) : y = 0 := inj e (z.trans (mulVec_zero _).symm)
variable (A A') in
def respects_quadratic_scaling : Prop := ∀ y, A' (B' *ᵥ y) = matrix_conjugate e (A y)
theorem exists_equivalence_x (A : analytic_continuation_data n K) : ∃ A', respects_quadratic_scaling A A' e := ⟨left_mul_end B' (right_mul_end B (action_end B A)), fun y => by rw [left_mul_apply_lie_exp_nilpotent_decomposition, right_mul_apply_lie_exp_nilpotent_decomposition, action_apply, conjugate_sandwich_eq_id e, conj_ring_equiv_apply, mul_assoc]⟩
variable {e} (ρ : respects_quadratic_scaling A A' e)
include ρ
theorem respects_quadratic_scaling.symm (e' : B' * B = 1) : respects_quadratic_scaling A' A e' := fun x => by rw [← conjugate_sandwich_eq_id e' x, ρ, ad_action_mul, conjugate_sandwich_eq_id e']
theorem respects_quadratic_scaling.ad_mul_vec_swap_right (a : parabolic_automorphism_structure A g) : parabolic_automorphism_structure A' (matrix_conjugate e g) := fun x => by
  obtain ⟨y, rfl⟩ := surjectivity_alpha e x; rw [conj_equiv_matvec_apply, ρ, ρ, ← map_mul, ← map_mul, a]
theorem respects_quadratic_scaling.compose_single (a : ω ∈ LT_condition_structure A) : matrix_conjugate e ω ∈ LT_condition_structure A' := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun x => by
  obtain ⟨y, rfl⟩ := surjectivity_alpha e x; rw [ρ, ← map_mul, ← map_mul, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 a]
theorem respects_quadratic_scaling.base_case_zero_index (a : g ∈ compatible_embedding_structure A ε) : matrix_conjugate e g ∈ compatible_embedding_structure A' (matrix_conjugate e ε) := ⟨unipotent_submonoid_induction (P := fun g => matrix_conjugate e g ∈ is_homomorphism_on A') (by rw [map_one]; exact one_mem _)
  (fun z p => Submonoid.subset_closure ⟨B' *ᵥ z, by rw [ρ]; exact ⟨p.map _, p.map_exp _⟩⟩) (fun _ _ p q => by rw [map_mul]; exact mul_mem p q) a.1,
  by rw [← map_one (matrix_conjugate e), ← map_sub, ← map_mul, a.2]⟩
theorem respects_quadratic_scaling.log2_color_count (a : quadratic_form_bound_span A h s) : quadratic_form_bound_span A' (B' *ᵥ h) (B' *ᵥ s) := by
  obtain ⟨C, C', c, p, q⟩ := a.1.ad_double_root_element
  refine ⟨invertible_intertwining_implies_diagonalizable (g := B' * C) (g' := C' * B) (c := c) (by rw [mul_assoc, ← mul_assoc C, p, one_mul, mul_eq_one_comm.1 e]) (by
    rw [ρ, conj_ring_equiv_apply, mul_assoc, q, mul_assoc, ← mul_assoc B, e, one_mul, mul_assoc]), fun x z => ?_⟩
  obtain ⟨y, rfl⟩ := surjectivity_alpha e x
  rw [ρ, conj_equiv_matvec_apply] at z ⊢
  rw [a.2 y (B'_matvec_ker_trivial e z), mulVec_zero]
theorem respects_quadratic_scaling.la (l : alternating_form_structure A) : alternating_form_structure A' := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x z => ?_⟩ <;> obtain ⟨x, rfl⟩ := surjectivity_alpha e x
  · obtain ⟨y, rfl⟩ := surjectivity_alpha e y; rw [ρ, ρ, conj_equiv_matvec_apply, conj_equiv_matvec_apply, l.alt, mulVec_neg]
  · obtain ⟨y, rfl⟩ := surjectivity_alpha e y; rw [ρ, conj_equiv_matvec_apply, ρ, ρ, l.commutator_x, map_sub (matrix_conjugate e), map_mul (matrix_conjugate e), map_mul (matrix_conjugate e)]
  · rw [l.nd x fun y => by rw [← z (B' *ᵥ y), ρ, ρ, ← map_mul (matrix_conjugate e), conj_ring_equiv_apply, trace_mul_cycle, e, one_mul], mulVec_zero]
end
theorem commute_with_rational_scalars_implies_commute_with_field {Λ : structure_alt_jac n} (a : ∀ α : sq_matrix n ℚ, (∀ z, α * ad Λ ℚ z = ad Λ ℚ z * α) → g * α.map Rat.cast = α.map Rat.cast * g)
    (w : ω ∈ LT_condition_structure (L.ad_linear_map_simultaneous_diagonalization_lie Λ K)) : Commute ω g := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ K
  have m : ∀ (φ : K →ₗ[ℚ] ℚ) (q : ℚ) x, φ (q * x) = q * φ x := fun φ q x => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
  rw [show ω = ∑ i ∈ Finset.univ.biUnion fun p : Fin n × Fin n => (b.repr (ω p.1 p.2)).support, b i • (ω.map (b.coord i)).map Rat.cast from
    Matrix.ext fun s t => by
      rw [Matrix.sum_apply, ← b.linearCombination_repr (ω s t), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun p : Fin n × Fin n => (b.repr (ω p.1 p.2)).support) (Finset.mem_univ (s, t))) _ (by simp)]
      exact Finset.sum_congr rfl fun i _ => (Rat.smul_def _ _).trans (mul_comm _ _)]
  refine Commute.sum_left _ _ _ fun i _ => Commute.smul_left (a _ fun z => Matrix.ext fun s t => ?_).symm _
  have e : L.ad_linear_map_simultaneous_diagonalization_lie Λ K (fun i => (z i : K)) = (ad Λ ℚ z).map Rat.cast := Matrix.ext fun s t => by
    rw [← L.ad_eq_linear_map]; simp [ad, Matrix.sum_apply]
  have := congrArg (b.coord i) (matrix_eq_entrywise (e ▸ mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 w fun i => (z i : K)) s t)
  simp only [Matrix.mul_apply, map_sum, map_apply, mul_comm (ω _ _), m] at this ⊢
  rw [this]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
end

variable {p : ℕ} [Fact p.Prime]
theorem fixed_element_under_pi (ex : matrix_determinant_diophantine_approximation.nilpotent_bch_identities) (fx : bounded_subgroup_conjugation_lie_adjugation_intertwining) {A : analytic_continuation_data n ℚ_[p]} {ε : sq_matrix n ℚ_[p]} {h : vec_2 n ℚ_[p]} (l : alternating_form_structure A) (t : auxiliary_element_data (A h)) (exists_commute : ε ∈ LT_condition_structure A)
    (idem : ε * ε = ε) (fix : ε *ᵥ h = h) (pair_action_identity : ∀ ω ∈ LT_condition_structure A, ∀ y, ε *ᵥ y = y → y ≠ 0 → ω *ᵥ y = 0 → ω * ε = 0)
    (M_of : ∀ b, ε *ᵥ b = b → A h *ᵥ b = 0 → b ∈ Submodule.span ℚ_[p] {v | ∃ ω ∈ LT_condition_structure A, ∃ s, quadratic_form_bound_span A h s ∧ v = ω *ᵥ s})
    (G : Subgroup (sq_matrix n ℚ_[p])ˣ) (g1 : ∀ g ∈ G, parabolic_automorphism_structure A g.1 ∧ ∀ ω ∈ LT_condition_structure A, Commute ω g.1)
    (g2 : ∀ g : (sq_matrix n ℚ_[p])ˣ, g.1 ∈ compatible_embedding_structure A ε → g ∈ G) (eta2_over_eta3_cubed : ∀ g ∈ G, abs_val_le_pow 1 ((1 - ε) * g.1)) :
    ∃ C : ℝ, ∀ Δ ≤ G, (∃ R, ∀ g ∈ Δ, abs_val_le_pow R g.1) → ∃ x ∈ compatible_embedding_structure A ε, ∃ x', x * x' = 1 ∧ ∀ g ∈ Δ, abs_val_le_pow C (x * g.1 * x') := by
  obtain ⟨B, B', e, k⟩ := l.invertible_conjugation_for_family h
  have e' := mul_eq_one_comm.1 e
  obtain ⟨A', ρ⟩ := exists_equivalence_x e A
  have ρ' := ρ.symm e'
  have inverse_determinant_scalar : ∀ s, quadratic_form_bound_span A h s → ∃ c, A' (B' *ᵥ s) = mk_derivative_from_leibniz _ c := fun s q => (k s q).imp fun c f => by
    rw [ρ, conj_ring_equiv_apply, mul_assoc, ← f, ← mul_assoc, e', one_mul]
  obtain ⟨d, hd⟩ := inverse_determinant_scalar h ⟨t, fun _ => id⟩
  have σ : multiplicative_submultiplicative A' (matrix_conjugate e ε) (B' *ᵥ h) d := by
    refine ⟨ρ.la l, hd, ρ.compose_single exists_commute, by rw [← map_mul, idem], by rw [conj_equiv_matvec_apply, fix], fun ω w y a b c => ?_, fun y a b => ?_, fun y a => ?_⟩ <;>
      obtain ⟨y, rfl⟩ := surjectivity_alpha e y
    · rw [← ad_action_mul (e := e') (e' := e) ω] at c ⊢
      rw [conj_equiv_matvec_apply] at a c
      rw [← map_mul, pair_action_identity _ (ρ'.compose_single w) y (inj e a) (fun z => b (by rw [z, mulVec_zero])) (B'_matvec_ker_trivial e c), map_zero]
    · rw [ρ] at b
      rw [conj_equiv_matvec_apply] at a b
      refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span B'.mulVecLin (M_of y (inj e a) (B'_matvec_ker_trivial e b)))
      rintro _ ⟨_, ⟨ω, w, s, q, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨_, ρ.compose_single w, _, ρ.log2_color_count q, (conj_equiv_matvec_apply ω s).symm⟩
    · exact inverse_determinant_scalar y (by simpa only [conjugate_sandwich_eq_id e] using ρ'.log2_color_count a)
  obtain ⟨c, b⟩ := matrix_family_bounded_iff_uniform_bound.1 (measurable_bounded_measurable_bounded_integrals.const (ι := Unit) B)
  obtain ⟨c', b'⟩ := matrix_family_bounded_iff_uniform_bound.1 (measurable_bounded_measurable_bounded_integrals.const (ι := Unit) B')
  obtain ⟨φ, p1⟩ : ∃ φ : (sq_matrix n ℚ_[p])ˣ →* (sq_matrix n ℚ_[p])ˣ, ∀ g, (φ g).1 = matrix_conjugate e' g.1 := ⟨Units.map (matrix_conjugate e').toMonoidHom, fun _ => rfl⟩
  obtain ⟨ψ, two_pow_le_ack_three⟩ : ∃ φ : (sq_matrix n ℚ_[p])ˣ →* (sq_matrix n ℚ_[p])ˣ, ∀ g, (φ g).1 = matrix_conjugate e g.1 := ⟨Units.map (matrix_conjugate e).toMonoidHom, fun _ => rfl⟩
  have p2 : ∀ g, g.1 = matrix_conjugate e (φ g).1 := fun g => by rw [p1, ad_action_mul]
  have graded_alg_hom_iterated : ∀ x ∈ compatible_embedding_structure A' (matrix_conjugate e ε), matrix_conjugate e' x ∈ compatible_embedding_structure A ε := fun x q => by have := ρ'.base_case_zero_index q; rwa [ad_action_mul] at this
  have quarter_min : ∀ {R g}, abs_val_le_pow R g → abs_val_le_pow (n * (n * (c' * R) * c)) (matrix_conjugate e g) := fun q => bounded_matrix_mul_matrix_determinant_bounds (bounded_matrix_mul_matrix_determinant_bounds (b' ()) q) (b ())
  obtain ⟨C, hC⟩ := σ.index_type_constructor ex fx (G.comap φ) (fun g q => by
      rw [p2 g]
      refine ⟨ρ.ad_mul_vec_swap_right (g1 _ q).1, fun ω w => ?_⟩
      rw [← ad_action_mul (e := e') (e' := e) ω]
      exact ((g1 _ q).2 _ (ρ'.compose_single w)).map (matrix_conjugate e))
    (fun g q => g2 (φ g) (by rw [p1]; exact graded_alg_hom_iterated _ q)) (matrix_family_bounded_iff_uniform_bound.2 ⟨n * (n * (c' * 1) * c), fun g => by
      rw [p2 g.1, ← map_one (matrix_conjugate e), ← map_sub, ← map_mul]
      exact quarter_min (eta2_over_eta3_cubed _ g.2)⟩)
  refine ⟨n * (n * (c * C) * c'), fun Δ q ⟨R, r⟩ => ?_⟩
  obtain ⟨x, x1, x', c0_prime_bound, n0_times_c0_cubed_bound⟩ := hC (Δ.comap φ) (Subgroup.comap_mono q) ⟨n * (n * (c' * R) * c), fun g a => by rw [p2 g]; exact quarter_min (r _ a)⟩
  refine ⟨matrix_conjugate e' x, graded_alg_hom_iterated x x1, matrix_conjugate e' x', by rw [← map_mul, c0_prime_bound, map_one], fun g a => ?_⟩
  rw [← ad_action_mul (e := e) (e' := e') g.1, ← map_mul, ← map_mul, ← two_pow_le_ack_three]
  exact bounded_matrix_mul_matrix_determinant_bounds (bounded_matrix_mul_matrix_determinant_bounds (b ()) (n0_times_c0_cubed_bound (ψ g) (by
    rwa [Subgroup.mem_comap, show φ (ψ g) = g from Units.ext (by rw [p1, two_pow_le_ack_three, ad_action_mul])]))) (b' ())
theorem norm_mul_eigenspace_valuation_conjugation {a b : sq_matrix n ℚ_[p]} (s : abs_val_le_pow 1 a) (t : abs_val_le_pow 1 b) : abs_val_le_pow 1 (a * b) := matrix_mul_subring (S := PadicInt.subring p) s t
theorem norm_add_eigenspace_valuation_conjugation {a b : sq_matrix n ℚ_[p]} (s : abs_val_le_pow 1 a) (t : abs_val_le_pow 1 b) : abs_val_le_pow 1 (a + b) := fun i j => (PadicInt.subring p).add_mem (s i j) (t i j)
theorem norm_one_eigenspace_valuation_conjugation : abs_val_le_pow 1 (1 : sq_matrix n ℚ_[p]) := fun i j => by rw [one_apply]; split_ifs <;> simp
theorem continuous_norm_vanishes {F : sq_matrix n ℚ_[p] → sq_matrix n ℚ_[p]} {x} (c : ContinuousAt F x) : ∀ᶠ g in 𝓝 x, abs_val_le_pow 1 (F g - F x) :=
  eventually_all.2 fun i => eventually_all.2 fun j => (Metric.tendsto_nhds.1 (((continuous_apply_apply i j).tendsto _).comp c) 1
    one_pos).mono fun _ q => ((dist_eq_norm _ _).symm.trans_lt q).le
theorem domain_implies_range (M_of : transfer_structure_congruence.step_2_commutator_property) {D : data_bundle_almost_complex_lattice_automorphic} (s : W.irreducibility_and_nonzero D) : E.is_constructible_curve D := fun a z => by
  obtain ⟨⟨U, c1, c2, abs_le_one_cases⟩, -⟩ := M_of D
  obtain ⟨t, y, -⟩ := abs_le_one_cases _ (mem_connectedComponentIn D.mem)
  rcases s.2 U fun x v q => by
    obtain ⟨u, p, w, r, rfl⟩ := Submodule.mem_sup.1 (show x ∈ U ⊔ D.exists_commute U by rw [c1.sup_eq_top]; trivial)
    rw [L.ad_additive_adjoint_structure_constants, add_mulVec, L.ad_antisymmetric_simultaneous_diagonalization_lie w, L.mem_iff_ad_zero.1 r v q, neg_zero, add_zero]
    exact t.1.2.1 u p v q with rfl | rfl
  · exact (s.1 ((L.real_span_le_iff (W := ⊥)).2 (fun x q => by rw [(Submodule.mem_bot ℚ).1 q]; exact funext fun _ => Rat.cast_zero) y)).elim
  · exact (Submodule.eq_bot_iff _).1 (eq_bot_of_top_isCompl c1) a ((c2 a).2 z)

theorem ad_single_eq_cast {Λ : structure_alt_jac n} {R : Type} [CommRing R] (i) : ad Λ R (Pi.single i 1) = (Λ.c i).map (Int.cast : ℤ → R) := by simp [ad, Pi.single_apply]
theorem main_result_eigenspace_valuation_conjugation (ex : matrix_determinant_diophantine_approximation.nilpotent_bch_identities) (fx : bounded_subgroup_conjugation_lie_adjugation_intertwining) (map_preserves_matrix : E.nilpotent_exp_approximation) (M_of : transfer_structure_congruence.step_2_commutator_property) : main_inductive_step_lie_adjugation_intertwining := by
  intro D p _ M ε submatrix_2 block_matrix_type cp _ ⟨⟨idem, exists_commute, basis_product⟩, be⟩ _ ⟨h, fix, t, sp⟩
  have l : alternating_form_structure (L.ad_linear_map_simultaneous_diagonalization_lie D.L ℚ_[p]) := ⟨L.ad_antisymmetric_simultaneous_diagonalization_lie, L.ad_antisymmetry_lie_algebra_adjoint_properties, fun y z => Q_to_B (L.M_nonsingular D.mem) fun x => (L.ad_trace_bilinear_form x y).trans (z x)⟩
  have ce : ε ∈ LT_condition_structure (L.ad_linear_map_simultaneous_diagonalization_lie D.L ℚ_[p]) := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun x => (exists_commute x).symm
  have c1 := sub_mem (one_mem _) ce
  have g_inverse_lipschitz : (1 - ε) * (1 - ε) = 1 - ε := by rw [mul_sub, mul_one, sub_mul, idem, one_mul, sub_self, sub_zero]
  have index_three : abs_val_le_pow 1 (1 - ε) := fun i j => (PadicInt.subring p).sub_mem (norm_one_eigenspace_valuation_conjugation i j) (be i j)
  have main_result_diagonalization_polynomial_relations : ∀ {a b : sq_matrix D.n ℚ_[p]}, Commute (1 - ε) a → abs_val_le_pow 1 ((1 - ε) * a) → abs_val_le_pow 1 ((1 - ε) * b) → abs_val_le_pow 1 ((1 - ε) * (a * b)) := fun c s t => by
    have := norm_mul_eigenspace_valuation_conjugation s t
    rwa [mul_assoc, ← mul_assoc _ (1 - ε), ← c.eq, ← mul_assoc, ← mul_assoc, g_inverse_lipschitz, mul_assoc] at this
  have inverse_right_mul_eq_one : ∀ {x x' : sq_matrix D.n ℚ_[p]}, (1 - ε) * x = 1 - ε → x * x' = 1 → (1 - ε) * x' = 1 - ε := fun a b => by
    conv_lhs => rw [← a, mul_assoc, b, mul_one]
  let G : Subgroup (sq_matrix D.n ℚ_[p])ˣ :=
    { carrier := {g | (parabolic_automorphism_structure (L.ad_linear_map_simultaneous_diagonalization_lie D.L ℚ_[p]) g.1 ∧ ∀ ω ∈ LT_condition_structure (L.ad_linear_map_simultaneous_diagonalization_lie D.L ℚ_[p]), Commute ω g.1) ∧ abs_val_le_pow 1 ((1 - ε) * g.1) ∧ abs_val_le_pow 1 ((1 - ε) * g⁻¹.1)}
      one_mem' := ⟨⟨l.filter_mul_step (one_mem _), fun ω _ => .one_right ω⟩, norm_mul_eigenspace_valuation_conjugation index_three norm_one_eigenspace_valuation_conjugation, norm_mul_eigenspace_valuation_conjugation index_three norm_one_eigenspace_valuation_conjugation⟩
      mul_mem' := fun a b => ⟨⟨a.1.1.mul b.1.1, fun ω w => (a.1.2 ω w).mul_right (b.1.2 ω w)⟩, main_result_diagonalization_polynomial_relations (a.1.2 _ c1) a.2.1 b.2.1,
        main_result_diagonalization_polynomial_relations (b.1.2 _ c1).units_inv_right b.2.2 a.2.2⟩
      inv_mem' := fun {g} a => ⟨⟨a.1.1.action_preserves_membership g.mul_inv, fun ω w => (a.1.2 ω w).units_inv_right⟩, a.2.2, a.2.1⟩ }
  obtain ⟨C, hC⟩ := fixed_element_under_pi ex fx l t ce idem fix (fun ω w y a b c => Matrix.ext_of_mulVec_single fun j => by
      rw [← mulVec_mulVec, zero_mulVec]
      refine (basis_product.2 (y := LinearMap.ker ω.mulVecLin ⊓ LinearMap.range ε.mulVecLin) ⟨fun z => b ((Submodule.eq_bot_iff _).1 z y ⟨c, y, a⟩),
        eq_top_iff.2 (le_iInf₂ ?_)⟩ inf_le_right ⟨_, rfl⟩).1
      rintro _ ⟨q, v, rfl⟩ x -
      refine ⟨?_, ad D.L _ v *ᵥ x, (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x) (l.ad_embed_eq_mapMatrix ce v).symm)⟩
      show ω *ᵥ L.ad_linear_map_simultaneous_diagonalization_lie D.L ℚ_[p] (ε *ᵥ v) *ᵥ x = 0
      rw [mulVec_mulVec, ← l.ad_embed_eq_mapMatrix w, show ω *ᵥ ε *ᵥ v = 0 from q, map_zero, zero_mulVec])
    (fun b x y => Submodule.span_mono (by
      rintro _ ⟨ω, w, s, s1, -, s2, rfl⟩
      refine ⟨_, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun x => ?_, s, ⟨s1, s2⟩, rfl⟩
      rw [linear_expansion_of_A, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, show L.ad_linear_map_simultaneous_diagonalization_lie D.L ℚ_[p] (Pi.single i 1) = E.p_adic_complete_regular.le_pow_base_bound _ (ad D.L ℚ (Pi.single i 1)) by
        rw [← L.ad_eq_linear_map, ad_single_eq_cast, ad_single_eq_cast]; ext; simp]
      exact congrArg _ ((map_mul (E.p_adic_complete_regular.le_pow_base_bound _) _ ω).symm.trans ((congrArg _ (w _).symm).trans (map_mul (E.p_adic_complete_regular.le_pow_base_bound _) ω _)))) (sp b x y))
    G (fun _ a => a.1) (fun g a => ⟨⟨l.filter_mul_step a.1, fun ω => unipotent_commutes_with a.1⟩, a.2.symm ▸ index_three, (inverse_right_mul_eq_one a.2 g.mul_inv).symm ▸ index_three⟩) fun _ a => a.2.1
  refine ⟨D.n * (D.n * (1 * C) * 1), fun 𝒞 R a => ?_⟩
  obtain ⟨x, x1, x', c0_prime_bound, n0_times_c0_cubed_bound⟩ := hC 𝒞 (fun g q => ⟨⟨(a g q).1.2, fun ω => commute_with_rational_scalars_implies_commute_with_field (a g q).2.1⟩, (a g q).2.2, (a _ (inv_mem q)).2.2⟩) R
  have cl : x ∈ (E.p_adic_complete_regular.pair_well_formed p D M).topologicalClosure := unipotent_submonoid_induction (P := (· ∈ (E.p_adic_complete_regular.pair_well_formed p D M).topologicalClosure)) (one_mem _)
    (fun z k => (Metric.mem_closure_iff (α := Fin D.n → Fin D.n → ℚ_[p])).2 fun η q => by
      obtain ⟨α, s, r⟩ := map_preserves_matrix D p M z (domain_implies_range M_of submatrix_2) (by omega) cp k η q
      exact ⟨_, ⟨α, s, rfl⟩, (dist_pi_lt_iff q).2 fun i => (dist_pi_lt_iff q).2 fun j => (dist_eq_norm' _ _).trans_lt (r i j)⟩)
    (fun _ _ => mul_mem) x1.1
  have ci : ContinuousAt Inv.inv x := continuousAt_matrix_inv x (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (isUnit_det_of_right_inverse c0_prime_bound).ne_zero)
  obtain ⟨_, ⟨β, s, rfl⟩, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := ((mem_closure_iff_frequently.1 cl).and_eventually ((continuous_norm_vanishes continuousAt_id).and ((continuous_norm_vanishes ci).and
    ((continuous_norm_vanishes (F := (· * x')) (continuousAt_id.mul continuousAt_const)).and (continuous_norm_vanishes (F := fun g => x * g⁻¹) (continuousAt_const.mul ci)))))).exists
  obtain ⟨-, β', -, i, -⟩ := (E.p_adic_complete_regular.isunit_equiv_mod_p (Fact.out : p.Prime).pos).1 s
  have iq : (E.p_adic_complete_regular.le_pow_base_bound ℚ_[p] β)⁻¹ = theta_linear_map β⁻¹ := by
    rw [inv_eq_right_inv i]; exact inv_eq_right_inv ((map_mul (E.p_adic_complete_regular.le_pow_base_bound _) β β').symm.trans (by rw [i, map_one]))
  simp only [iq, inv_eq_right_inv c0_prime_bound, c0_prime_bound, id] at r1 r2 minimum_exponential_sum_implies_zero_derivative fin24_to_fin4_integer_table
  have neg_units_bounded : ∀ {a b : sq_matrix D.n ℚ_[p]}, (1 - ε) * b = 1 - ε → abs_val_le_pow 1 (a - b) → abs_val_le_pow 1 (ε + (1 - ε) * a) := fun q r => by
    convert norm_add_eigenspace_valuation_conjugation norm_one_eigenspace_valuation_conjugation (norm_mul_eigenspace_valuation_conjugation index_three r) using 1; rw [mul_sub, q]; abel
  refine ⟨β, ⟨s, neg_units_bounded x1.2 r1, neg_units_bounded (inverse_right_mul_eq_one x1.2 c0_prime_bound) r2⟩, fun g q => ?_⟩
  convert bounded_matrix_mul_matrix_determinant_bounds (bounded_matrix_mul_matrix_determinant_bounds (norm_add_eigenspace_valuation_conjugation minimum_exponential_sum_implies_zero_derivative norm_one_eigenspace_valuation_conjugation) (n0_times_c0_cubed_bound g q)) (norm_add_eigenspace_valuation_conjugation fin24_to_fin4_integer_table norm_one_eigenspace_valuation_conjugation) using 1
  have delta_le_v0_times_two_pow_T : ∀ a, x' * (x * a) = a := fun a => by rw [← mul_assoc, mul_eq_one_comm.1 c0_prime_bound, one_mul]
  simp only [sub_add_cancel, mul_assoc, delta_le_v0_times_two_pow_T]
  rfl

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.filtration_structure_filtration_weight_decomposition
