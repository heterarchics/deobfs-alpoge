import Proofs.real_complex_vector_map
import Proofs.witness_complexity_transfer

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.C
open Matrix Complex
open almost_complex_lattice_automorphic (structure_alt_jac ad transpose_relation unit_conjugate multiplicative_action_instance)
open almost_complex_lattice_automorphic.L (parabolic_automorphism_structure M_nonsingular ad_zero_simultaneous_diagonalization_lie gl_int_to_matrix_R gl_int_to_matrix_R_inv M_invariant_under_int_symplectic)
variable {n : ℕ} {L : structure_alt_jac n} {J₀ J : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {k : ℕ}

variable (L J₀ Γ) in
structure symplectic_change_of_basis {d : ℕ} (k : ℕ) (f : (Fin n → Fin d → ℂ) → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ J, eigenframe_def L J₀ J B}
  wt : ∀ J B, eigenframe_def L J₀ J B → ∀ g : Matrix (Fin d) (Fin d) ℂ, g.det ≠ 0 → f (of B * g :) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ J B, eigenframe_def L J₀ J B → f (gl_int_to_matrix_R ℂ γ * of B :) = f B
  bdd : ∃ C : ℝ, ∀ J B, eigenframe_def L J₀ J B → ‖f B‖ ^ 2 * ‖((of B)ᴴ * transpose_relation L ℂ * of B).det‖ ^ k ≤ C
variable (L J₀ Γ) in
def F_S_inverse (d : ℕ) : Set ((Fin n → ℝ) → ℂ) := {F | ∃ (k : ℕ) (f : (Fin n → Fin d → ℂ) → ℂ), symplectic_change_of_basis L J₀ Γ k f ∧
  ∀ J ∈ almost_complex_lattice_automorphic.affine_set L J₀, F J = 0 ↔ ∀ B, eigenframe_def L J₀ J B → f B = 0}

theorem eq_f_theta_series_lie_algebra_2 : almost_complex_lattice_automorphic.ring_like_structure_on_relation L J₀ Γ = theta_series_lie_algebra.ring_like_structure_on_relation (almost_complex_lattice_automorphic.affine_set L J₀) (F_S_inverse L J₀ Γ (almost_complex_lattice_automorphic.good_dim L J₀)) := by
  classical
  ext W
  constructor
  · rintro ⟨T, t, rfl⟩
    refine ⟨(fun f J => if ∀ B, eigenframe_def L J₀ J B → f B = 0 then 0 else 1) '' T, ?_, Set.ext fun J => and_congr_right fun _ => ?_⟩
    · rintro _ ⟨f, m, rfl⟩
      obtain ⟨k, a, b, c, d⟩ := t f m
      exact ⟨k, f, ⟨a, b, c, d⟩, fun J _ => by simp⟩
    · rw [Set.forall_mem_image]
      exact forall₂_congr fun f _ => show (∀ B, eigenframe_def L J₀ J B → f B = 0) ↔ _ by simp
  · rintro ⟨T, t, rfl⟩
    refine ⟨{f | (∃ k, almost_complex_lattice_automorphic.modular_form_structure L J₀ Γ k f) ∧ ∃ F ∈ T, ∀ J ∈ almost_complex_lattice_automorphic.affine_set L J₀, F J = 0 ↔ ∀ B, eigenframe_def L J₀ J B → f B = 0},
      fun f m => m.1, Set.ext fun J => and_congr_right fun j => ⟨fun e f ⟨_, F, p, q⟩ => (q J j).1 (e F p), fun e F p => ?_⟩⟩
    obtain ⟨k, f, ⟨a, b, c, d⟩, q⟩ := t p
    exact (q J j).2 (e f ⟨⟨k, a, b, c, d⟩, F, p, q⟩)

theorem analytic_on_matrix_multiplication {d : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (s : Set (Fin n → Fin d → ℂ)) :
    AnalyticOn ℂ (fun B : Fin n → Fin d → ℂ => (fun i j => (M * of B) i j : Fin n → Fin d → ℂ)) s :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := Fin n → Fin d → ℂ) (F' := Fin n → Fin d → ℂ)
    { toFun := fun B i j => (M * of B) i j
      map_add' := fun a b => Matrix.mul_add M (of a) (of b)
      map_smul' := fun c a => Matrix.mul_smul M c (of a) }).analyticOn s

theorem property_R_monotone_with_params (μ₀ : Fin n → ℂ) (f : period_domain_seminorm_axiom_bundle (trivial_structure_from_L L) μ₀ → ℂ) (s : Fin n → ℂ) (hs : s ∈ to_onnf_abbrev L 0 ℂ 2) (B : period_domain_seminorm_axiom_bundle (trivial_structure_from_L L) μ₀) :
    f ((1 + ad L ℂ s)ᵀ * of B :) = theta_series_lie_algebra.exp_decay_factor (bounded_of_le ℂ 0 ⬝ᵥ s) * f B := by
  rw [T_decomposition two_ne_zero hs, ad_zero_simultaneous_diagonalization_lie, add_zero, transpose_one, Matrix.one_mul, dotProduct_zero, theta_series_lie_algebra.exp_decay_factor, mul_zero, exp_zero, one_mul]
  rfl

theorem aeval_eq_sum_coeff {μ₀ : Fin n → ℂ} {s : Finset (Fin n → ℚ)} {f : (Fin n → ℚ) → period_domain_seminorm_axiom_bundle (trivial_structure_from_L L) μ₀ → ℂ}
    (h : ∀ χ ∈ s, modular_form_structure (trivial_structure_from_L L) μ₀ Γ k χ (f χ)) : modular_form_structure (trivial_structure_from_L L) μ₀ Γ k 0 fun B => ∑ χ ∈ s, f χ B where
  holo := Finset.analyticOn_fun_sum s fun χ m => (h χ m).holo
  wt μ B b g e := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun χ m => (h χ m).wt μ B b g e
  inv γ c μ B b := Finset.sum_congr rfl fun χ m => (h χ m).inv γ c μ B b
  index t ht _ B _ := property_R_monotone_with_params μ₀ (fun B => ∑ χ ∈ s, f χ B) t ht B
  bdd μ B b := by
    choose! C c using fun χ m => (h χ m).bdd μ B b
    exact ⟨∑ χ ∈ s, C χ, fun a p => (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ m => c χ m a p)⟩

theorem vanishing_equivalence_on_domain (h : J₀ ∈ almost_complex_lattice_automorphic.special_mu_set L) {d : ℕ} (hd : d = almost_complex_lattice_automorphic.good_dim L J₀) {f : (Fin n → Fin d → ℂ) → ℂ} (m : symplectic_change_of_basis L J₀ Γ k f)
    {F : Fin n → Fin d → ℂ} (p : eigenframe_def L J₀ J F) : (∀ B, eigenframe_def L J₀ J B → f B = 0) ↔ f F = 0 := by
  refine ⟨fun e => e F p, fun e B q => ?_⟩
  obtain ⟨B₀, b, c⟩ := frames h hd p.1
  obtain ⟨-, u, u1, double_submodule_via_product⟩ := c F p
  obtain ⟨-, v, v1, v2⟩ := c B q
  have e1 : f F * u.det ^ k = f B₀ := (congrArg (fun x => f x * u.det ^ k) double_submodule_via_product).trans (m.wt J B₀ b u u1)
  have e2 : f B * v.det ^ k = f B₀ := (congrArg (fun x => f x * v.det ^ k) v2).trans (m.wt J B₀ b v v1)
  rw [← e1, e, zero_mul] at e2
  exact (mul_eq_zero.1 e2).resolve_right (pow_ne_zero _ v1)

theorem gl_embedding_compatibility (γ : GL (Fin n) ℤ) : (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = gl_int_to_matrix_R ℂ γ := Matrix.ext fun _ _ => ofReal_intCast _

theorem up (h : J₀ ∈ almost_complex_lattice_automorphic.special_mu_set L) (ar : ∀ γ ∈ Γ, almost_complex_lattice_automorphic.preserves_structure L J₀ γ) {f : period_domain_seminorm_axiom_bundle (trivial_structure_from_L L) (real_to_complex J₀) → ℂ} (m : symplectic_change_of_basis L J₀ Γ k f) :
    modular_form_structure (trivial_structure_from_L L) (real_to_complex J₀) Γ k 0 fun B => f fun i j => ((transpose_relation L ℂ)⁻¹ * of B) i j := by
  have c : ∀ F : Matrix (Fin n) (Fin (good_dim (trivial_structure_from_L L) (real_to_complex J₀))) ℂ, (transpose_relation L ℂ)⁻¹ * (transpose_relation L ℂ * F) = F := fun F =>
    nonsing_inv_mul_cancel_left _ F (M_nonsingular (R := ℂ) h).isUnit
  refine ⟨m.holo.comp (analytic_on_matrix_multiplication _ _) ?_, fun μ B b g e => ?_, fun γ g μ B b => ?_,
    fun s hs _ B _ => property_R_monotone_with_params _ (fun B => f fun i j => ((transpose_relation L ℂ)⁻¹ * of B) i j) s hs B, fun μ B b => ?_⟩
  · rintro B ⟨μ, b⟩
    obtain ⟨J, F, p, rfl, rfl⟩ := complex_solution_decomposition h b
    exact ⟨J, show eigenframe_def L J₀ J ((transpose_relation L ℂ)⁻¹ * (transpose_relation L ℂ * of F) :) by rwa [c]⟩
  all_goals obtain ⟨J, F, p, rfl, rfl⟩ := complex_solution_decomposition h b
  · show f ((transpose_relation L ℂ)⁻¹ * (transpose_relation L ℂ * of F * g) :) * _ = f ((transpose_relation L ℂ)⁻¹ * (transpose_relation L ℂ * of F) :)
    rw [Matrix.mul_assoc, c, c]
    exact m.wt J F p g e
  · obtain ⟨J', F', p', -, e1, e2, -⟩ := GL_action_preserves_form h ((gl_stabilizer_complexify_iff h).2 (ar γ g)) p
    rw [gl_embedding_compatibility] at e1 e2
    show f ((transpose_relation L ℂ)⁻¹ * ((gl_int_to_matrix_R ℂ γ)ᵀ * (transpose_relation L ℂ * of F)) :) = f ((transpose_relation L ℂ)⁻¹ * (transpose_relation L ℂ * of F) :)
    rw [e2, c, c, e1]
    exact (m.inv γ g J' F' p').symm
  · obtain ⟨C, q⟩ := m.bdd
    obtain ⟨B₀, -, r⟩ := frames h (at_J0_eq_one h) p.1
    have r := pow_pos (norm_pos_iff.2 (r F p).1) k
    refine ⟨√(C / ‖((of F)ᴴ * transpose_relation L ℂ * of F).det‖ ^ k), fun a u => Real.le_sqrt_of_sq_le ((le_div_iff₀ r).2 ?_)⟩
    obtain ⟨J', F', p', -, -, e2, g_inverse_lipschitz⟩ := GL_action_preserves_form h u p
    show ‖f ((transpose_relation L ℂ)⁻¹ * ((a.map ofReal)ᵀ * (transpose_relation L ℂ * of F)) :)‖ ^ 2 * _ ≤ C
    rw [e2, c, g_inverse_lipschitz]
    exact q J' F' p'

theorem teichmuller_downward (h : J₀ ∈ almost_complex_lattice_automorphic.special_mu_set L) (ar : ∀ γ ∈ Γ, almost_complex_lattice_automorphic.preserves_structure L J₀ γ) {f : period_domain_seminorm_axiom_bundle (trivial_structure_from_L L) (real_to_complex J₀) → ℂ}
    (m : modular_form_structure (trivial_structure_from_L L) (real_to_complex J₀) Γ k 0 f) : symplectic_change_of_basis L J₀ Γ k fun F => f fun i j => (transpose_relation L ℂ * of F) i j := by
  refine ⟨m.holo.comp (analytic_on_matrix_multiplication _ _) fun F ⟨J, p⟩ => ⟨_, (complexify_solution_iff h F).2 p⟩, fun J F p g e => ?_, fun γ g J F p => ?_, ?_⟩
  · show f (transpose_relation L ℂ * (of F * g) :) * _ = _
    rw [← Matrix.mul_assoc]
    exact m.wt _ _ ((complexify_solution_iff h F).2 p) g e
  · refine Eq.trans (congrArg f ?_) (m.inv γ⁻¹ (inv_mem g) _ _ ((complexify_solution_iff h F).2 p))
    show transpose_relation L ℂ * (gl_int_to_matrix_R ℂ γ * of F) = (gl_int_to_matrix_R ℂ γ⁻¹)ᵀ * (transpose_relation L ℂ * of F)
    conv_lhs => rw [← M_invariant_under_int_symplectic (ar _ (inv_mem g))]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (gl_int_to_matrix_R ℂ γ⁻¹), (gl_int_to_matrix_R_inv γ).2, Matrix.one_mul, Matrix.mul_assoc]
  · obtain ⟨B₀, b, c⟩ := frames h (at_J0_eq_one h) (mem_connectedComponentIn h)
    obtain ⟨C, q⟩ := m.bdd _ _ ((complexify_solution_iff h B₀).2 b)
    refine ⟨C ^ 2 * ‖((of B₀)ᴴ * transpose_relation L ℂ * of B₀).det‖ ^ k, fun J F p => ?_⟩
    obtain ⟨a, u, e⟩ := trans h p.1
    obtain ⟨J', F', p', e0, -, e2, g_inverse_lipschitz⟩ := GL_action_preserves_form h u b
    obtain rfl : J' = J := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u.1.isUnit) (e0.trans e.symm)
    obtain ⟨B, -, r⟩ := frames h (at_J0_eq_one h) p.1
    obtain ⟨-, v, v1, v2⟩ := r F p
    obtain ⟨-, w, w_of_EE_identity, w_of_WEx_identity⟩ := r F' p'
    have z : of F = of F' * (w⁻¹ * v) := by rw [v2, w_of_WEx_identity, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ w_of_EE_identity.isUnit]
    have integer_matrix_one : (w⁻¹ * v).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero (isUnit_nonsing_inv_det _ w_of_EE_identity.isUnit).ne_zero v1
    generalize w⁻¹ * v = t at z integer_matrix_one
    have y := m.wt _ _ ((complexify_solution_iff h F').2 p') t integer_matrix_one
    have x := q a u
    change ‖f ((a.map ofReal)ᵀ * (transpose_relation L ℂ * of B₀) :)‖ ≤ C at x
    change f (transpose_relation L ℂ * of F' * t :) * _ = f (transpose_relation L ℂ * of F' :) at y
    rw [e2, ← y, Matrix.mul_assoc, ← z, norm_mul, norm_pow] at x
    show ‖f (transpose_relation L ℂ * of F :)‖ ^ 2 * _ ≤ _
    generalize ‖f (transpose_relation L ℂ * of F :)‖ = N, norm_nonneg (f (transpose_relation L ℂ * of F :)) = hN at x ⊢
    rw [g_inverse_lipschitz, z, automorphic_forms_lie_algebra.gram_matrix_invariance.inner_product_of_Z_up, mul_pow, ← mul_assoc, ← pow_mul, mul_comm 2 k, pow_mul, ← mul_pow]
    gcongr

theorem rational_span_real_membership (U : Set (Fin n → ℚ)) :
    real_to_complex J ∈ theta_series_lie_algebra.span_rational_set ℂ U ↔ J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' U) := by
  refine ⟨fun m => ?_, fun m => Submodule.smul_mem _ (-I) (x := unit_conjugate J) ?_⟩
  · rw [← neg_imag_of_neg_i_mul_is_id J, ← one_smul ℂ (real_to_complex J)]
    generalize real_to_complex J = z at m
    generalize (1 : ℂ) = c
    induction m using Submodule.span_induction generalizing c with
    | mem x p =>
      obtain ⟨x, p, rfl⟩ := p
      convert Submodule.smul_mem _ (-c.im) (Submodule.subset_span (Set.mem_image_of_mem _ p)) using 1
      funext i; simp [embed_to_r_vector]
    | zero => convert Submodule.zero_mem _; funext i; simp [embed_to_r_vector]
    | add x y _ _ p q => convert Submodule.add_mem _ (p c) (q c) using 1; funext i; simp [embed_to_r_vector]; ring
    | smul a x _ p => rw [smul_smul]; exact p _
  · induction m using Submodule.span_induction with
    | mem x p =>
      obtain ⟨x, p, rfl⟩ := p
      exact Submodule.subset_span ⟨x, p, funext fun i => by simp [unit_conjugate]⟩
    | zero => convert Submodule.zero_mem _; funext i; simp [unit_conjugate]
    | add x y _ _ p q => convert Submodule.add_mem _ p q using 1; funext i; simp [unit_conjugate]
    | smul a x _ p => convert Submodule.smul_mem _ (a : ℂ) p using 1; funext i; simp [unit_conjugate]

theorem equiv_power_char {J' : Fin n → ℝ} : Eqv (trivial_structure_from_L L) Γ (real_to_complex J) (real_to_complex J') ↔ ∃ γ ∈ Γ, J' = multiplicative_action_instance γ J := by
  have e : ∀ γ : GL (Fin n) ℤ, (γ.1.map (Int.cast : ℤ → ℂ) * (1 + ad L ℂ 0)) *ᵥ real_to_complex J = real_to_complex (multiplicative_action_instance γ J) := fun γ => by
    rw [ad_zero_simultaneous_diagonalization_lie, add_zero, mul_one, multiplicative_action_instance, ← real_to_complex_commutes_matvec, gl_embedding_compatibility]
  refine exists_congr fun γ => and_congr_right fun _ => ⟨fun ⟨s, m, p⟩ => ?_, fun p => ⟨0, zero_mem _, p ▸ (e γ).symm⟩⟩
  obtain rfl : s = 0 := by
    refine (Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ m)
    rintro _ ⟨x, p, rfl⟩
    obtain rfl : x = 0 := p
    exact funext fun i => Rat.cast_zero
  exact real_to_complex_injective (p.trans (e γ))

theorem jacobi_element_implication : main_property_implies_jacobi_element := fun H n L J₀ Γ h ar => by
  have z := H n (trivial_structure_from_L L) (real_to_complex J₀) Γ (imaginary_part_preserved L J₀ h) ⟨fun γ g => (gl_stabilizer_complexify_iff h).2 (ar.1 γ g),
    ar.2.imp fun T t => ⟨t.1, fun γ g => t.2 γ ((gl_stabilizer_complexify_iff h).1 g)⟩⟩
  have mp : Set.MapsTo real_to_complex (almost_complex_lattice_automorphic.affine_set L J₀) (automorphic_transfer_framework.affine_set (trivial_structure_from_L L) (real_to_complex J₀)) := fun J j => (mem_complexify_cone_iff h).2 j
  have ac : ∀ γ ∈ Γ, ∀ J ∈ almost_complex_lattice_automorphic.affine_set L J₀, multiplicative_action_instance γ J ∈ almost_complex_lattice_automorphic.affine_set L J₀ := fun γ g J j => (ar.1 γ g).2.le ⟨J, j, rfl⟩
  have bounded_of_succ : ∀ U, h_omega_set (trivial_structure_from_L L) (real_to_complex J₀) U = real_to_complex '' almost_complex_lattice_automorphic.h_omega_set L J₀ U := fun U => Set.ext fun μ =>
    ⟨fun m => by
      obtain ⟨J, j, rfl⟩ := (complexify_cone_eq_image h).le m.1
      exact ⟨J, ⟨j, (rational_span_real_membership _).1 m.2⟩, rfl⟩, by
      rintro ⟨J, j, rfl⟩
      exact ⟨mp j.1, (rational_span_real_membership _).2 j.2⟩⟩
  have hl : ∀ U, {J | ∃ γ ∈ Γ, ∃ J' ∈ almost_complex_lattice_automorphic.h_omega_set L J₀ U, J = multiplicative_action_instance γ J'} =
      almost_complex_lattice_automorphic.affine_set L J₀ ∩ real_to_complex ⁻¹' theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv (trivial_structure_from_L L) Γ) (h_omega_set (trivial_structure_from_L L) (real_to_complex J₀) U) := fun U => Set.ext fun J => by
    rw [bounded_of_succ]
    constructor
    · rintro ⟨γ, g, J', j, rfl⟩
      exact ⟨ac γ g J' j.1, _, ⟨J', j, rfl⟩, equiv_power_char.2 ⟨γ, g, rfl⟩⟩
    · rintro ⟨-, _, ⟨J', j, rfl⟩, e⟩
      obtain ⟨γ, g, e⟩ := equiv_power_char.1 e
      exact ⟨γ, g, J', j, e⟩
  replace z := opaque_triple_implication (𝓕 := F_S_inverse L J₀ Γ (good_dim (trivial_structure_from_L L) (real_to_complex J₀))) (S := almost_complex_lattice_automorphic.schneider_transcendence_height L J₀ Γ) (R := fun p q => ∃ γ ∈ Γ, q = multiplicative_action_instance γ p)
    (𝓖 := eval_family_on_support (trivial_structure_from_L L) (real_to_complex J₀) Γ) (T := schneider_transcendence_height (trivial_structure_from_L L) (real_to_complex J₀) Γ) (R' := Eqv (trivial_structure_from_L L) Γ) (complexify_cone_eq_image h).symm
    (main_bad_prime_application mp fun F ⟨k, s, f, a, b⟩ => ⟨F ∘ real_to_complex, ⟨k, _, teichmuller_downward h ar.1 (aeval_eq_sum_coeff fun χ m => (a χ m).1), fun J j => by
      obtain ⟨B, p, -⟩ := frames h (at_J0_eq_one h) j
      exact ⟨fun e B p => (b _ _ ((complexify_solution_iff h B).2 p)).1 e, fun e => (b _ _ ((complexify_solution_iff h B).2 p)).2 (e B p)⟩⟩,
      fun _ _ => Iff.rfl⟩)
    (pushforward_witness_existence mp fun F ⟨k, f, a, b⟩ => ⟨F ∘ embed_to_r_vector, ⟨k, {0}, fun _ B => f fun i j => ((transpose_relation L ℂ)⁻¹ * of B) i j, fun χ m => by
      rw [Finset.mem_singleton.1 m]
      exact ⟨up h ar.1 a, fun χ' m' x _ => by rw [Finset.mem_singleton.1 m']⟩, fun μ B p => by
      obtain ⟨J, E, q, rfl, rfl⟩ := complex_solution_decomposition h p
      rw [Finset.sum_singleton, Function.comp_apply, neg_imag_of_neg_i_mul_is_id, b J q.1, vanishing_equivalence_on_domain h (at_J0_eq_one h) a q]
      show _ ↔ f ((transpose_relation L ℂ)⁻¹ * (transpose_relation L ℂ * of E) :) = 0
      rw [nonsing_inv_mul_cancel_left _ _ (M_nonsingular (R := ℂ) h).isUnit]
      rfl⟩, fun J _ => by rw [Function.comp_apply, neg_imag_of_neg_i_mul_is_id]⟩)
    (fun W => ⟨fun ⟨U, a, b, c⟩ => ⟨_, ⟨U, a, bot_le, bounded_of_succ U ▸ b.image _, rfl⟩, c.trans (hl U)⟩,
      fun ⟨_, ⟨U, a, _, b, c⟩, e⟩ => ⟨U, a, (bounded_of_succ U ▸ b).of_image, by rw [e, c, hl]⟩⟩)
    (fun p hp q => ⟨fun ⟨γ, g, e⟩ => ⟨e ▸ ac γ g p hp, equiv_power_char.2 ⟨γ, g, e⟩⟩, fun e => equiv_power_char.1 e.2⟩) z
  rw [show Module.finrank ℚ (trivial_structure_from_L L).u = 0 from finrank_bot ℚ _, Nat.sub_zero, at_J0_eq_one h] at z
  unfold almost_complex_lattice_automorphic.structural_properties almost_complex_lattice_automorphic.finite_cover_exists_irreducible_component_dimension_3 almost_complex_lattice_automorphic.defect_condition almost_complex_lattice_automorphic.is_maximal_irreducible_in almost_complex_lattice_automorphic.codimension_irreducible_component_dimension_3 almost_complex_lattice_automorphic.dim almost_complex_lattice_automorphic.irreducible_chain_indices almost_complex_lattice_automorphic.is_irreducible_component_irreducible_component_dimension_3
  rw [eq_f_theta_series_lie_algebra_2]
  refine ⟨⟨fun x hx => ?_, z.1.2.2⟩, z.2⟩
  have := z.1.1 x hx
  rwa [show theta_series_lie_algebra.relation_image_theta_series_lie_algebra (fun p q => ∃ γ ∈ Γ, q = multiplicative_action_instance γ p) {x} = {q | ∃ γ ∈ Γ, q = multiplicative_action_instance γ x} from
    Set.ext fun _ => exists_eq_left] at this
end automorphic_transfer_framework.C
