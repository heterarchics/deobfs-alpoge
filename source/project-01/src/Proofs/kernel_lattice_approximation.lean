import Proofs.integral_transcendence
import Proofs.closed_subgroup_compact_finite
import Proofs.lattice_index_bound
import Proofs.lattice_basis_function
import Proofs.complex_rotation_symmetric_forms
import Proofs.symplectic_form_decomposition_2

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix MvPolynomial

variable {g c N δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : V (Fin g) →ₗ[ℝ] V (Fin g)} {T : V (Fin c) →ₗ[ℝ] V (Fin g)}

noncomputable def kernel_lattice_def (T : V (Fin c) →ₗ[ℝ] V (Fin g)) : AddSubgroup (V (Fin c)) :=
  (range_of_embedding g).comap T.toAddMonoidHom

theorem mem_kernel_lattice_iff_exists_lie_lattice_element {a : V (Fin c)} : a ∈ kernel_lattice_def T ↔ ∃ l, T a = lattice_span l :=
  exists_congr fun _ => eq_comm

namespace integral_lattice_embedding

theorem kernel_lattice_le_full (h : integral_lattice_embedding Ω Ω' T) : kernel_lattice_def T ≤ range_of_embedding c := fun a ⟨l, hl⟩ =>
  (h.integral a l hl.symm).imp fun _ => Eq.symm

theorem scaling_and_range_property (h : integral_lattice_embedding Ω Ω' T) (he : spectral_projection_structure Ω e) (δ₀ : δ ≠ 0)
    (bounded_degree_polynomial_representation_height_integrality_etal : ∀ l, ∃ l', δ • e (lattice_span l) = lattice_span l') (range : LinearMap.range T = LinearMap.range e) :
    (∀ l, δ • lattice_span l ∈ kernel_lattice_def T) ∧ ∀ b ∈ negation_closed_subgroup (kernel_lattice_def T), ∃ l, T b = e (lattice_span l) := by
  let D := ((range_of_embedding g).map (δ • e).toAddMonoidHom).comap T.toAddMonoidHom
  have le (y) (hy : y ∈ D) : ∃ l, y = lattice_span l := by
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hy
    exact (bounded_degree_polynomial_representation_height_integrality_etal l).elim fun l' hl' => h.integral y l' (hl.symm.trans hl')
  have key {x} (hx : integer_symplectic_pairing D x) : δ • x ∈ kernel_lattice_def T := by
    refine mem_kernel_lattice_iff_exists_lie_lattice_element.2 (symplectic_integral_implies_lattice_element fun l => ?_)
    obtain ⟨a, ha⟩ := range.ge ⟨δ • lattice_span l, rfl⟩
    obtain ⟨y, hy⟩ := range.le ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := hx a ⟨_, ⟨l, rfl⟩, (map_nsmul e δ _).symm.trans ha.symm⟩
    refine ⟨-n, ?_⟩
    rw [← h.form, ha, ← he.adjoint, ← hy, he.idempotent, hy, ← Nat.cast_smul_eq_nsmul ℝ, sym_smul_right_theta_exponential_symmetry] at hn
    rw [sym_antisymmetric_theta_exponential_symmetry, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, sym_smul_left_theta_exponential_symmetry, hn, Int.cast_neg]
  refine ⟨fun l => key fun y hy => (le y hy).elim fun l' k => ⟨_, k ▸ sym_of_embed_pair_formula l l'⟩, fun b hb => ?_⟩
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ := integral_pairing_implies_lattice_membership_matrix_quadratic_forms_2 le (x := δ • b) fun x hx => (hb _ (key hx)).elim fun n hn => ⟨-n, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, sym_smul_right_theta_exponential_symmetry] at hn ⊢
    rw [sym_antisymmetric_theta_exponential_symmetry, mul_neg, hn, Int.cast_neg]⟩
  exact ⟨l, nsmul_right_injective δ₀ (hl.trans (map_nsmul T δ b)).symm⟩

theorem zmodq_module_extension (sym_implies : symmetric_positive_definite_imaginary Ω) (h : integral_lattice_embedding Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • lattice_span l ∈ kernel_lattice_def T) (L : (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → ℂ) →ₗ[ℂ] (Option (Option (Fin c)) → ℂ)) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (tower_exponent_bound_matrix_quadratic_forms c N * (range_of_embedding c).relIndex (negation_closed_subgroup (kernel_lattice_def T))) ∧
      ∀ a, eval (L (evaluation_2 N Ω (T a))) Q = 0 := by
  have J₀ := (relative_index_nonzero_and_bound δ₀ h.kernel_lattice_le_full exponent).1
  obtain ⟨R, hR, hi⟩ := homogeneous_vanishing_height.linear_independent_homogeneous_option_polynomials (κ := Option (Fin c))
    (((c + 1) * N ^ 2) ^ c * (range_of_embedding c).relIndex (negation_closed_subgroup (kernel_lattice_def T)))
  rw [Fintype.card_option, Fintype.card_fin] at hR
  rw [tower_exponent_bound_matrix_quadratic_forms, mul_assoc]
  refine homogeneous_vanishing_height.dependent_eval_yields_common_vanishing_polynomial (fun a => L (evaluation_2 N Ω (T a))) hR hi fun hi => ?_
  have form (u) := periodic_eigenform_structure.eval (N := N) (Ω := Ω) (x := fun a => L (evaluation_2 N Ω a)) (w := 1) (fun v => by
    have e : (fun a => L (evaluation_2 N Ω a) v) =
        ∑ b, (fun _ => L (fun j => if b = j then 1 else 0) v) * fun a => evaluation_2 N Ω a b := by
      funext x
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp [mul_comm]
    rw [e]
    exact Finset.sum_induction _ _ (fun _ _ => periodic_eigenform_structure.add) periodic_eigenform_structure.zero_2 fun b _ =>
      (periodic_eigenform_structure.const _).mul (theta_weighted_homogeneous sym_implies hN b)) (hR u)
  obtain ⟨A, hA⟩ := h.linear
  have e := bounded_linear_independent_functions h.symm_implies hN N₀ (mul_ne_zero c.succ_ne_zero (mul_ne_zero
    (by positivity : ((c + 1) * N ^ 2) ^ c ≠ 0) J₀)) δ₀ h.kernel_lattice_le_full exponent
    (fun u => by
      simpa only [Fintype.prod_unique] using structure_differentiable_at_zero.prod_2 h.symm_implies (α := Unit) (fun _ => sym_implies) (fun _ => (form u).c_prime_is_valid)
        (fun _ => T) (fun _ => A) (fun _ => hA) fun a b => by rw [Fintype.sum_unique, h.form])
    (fun u l hl => funext fun a => by
      obtain ⟨m, hm⟩ := mem_kernel_lattice_iff_exists_lie_lattice_element.1 hl
      rw [← congrFun ((form u).period m) (T a)]
      simp only [sqrt_eight_lambda_eta, map_add, map_smul, hm, ← h.form]) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm c.succ,
    mul_pow _ (_ * _), mul_right_comm, ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) c.succ_ne_zero)

theorem relative_index_bound_lattice_preimage_index_bounds_2 (sym_implies : symmetric_positive_definite_imaginary Ω) (h : integral_lattice_embedding Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • lattice_span l ∈ kernel_lattice_def T) {S : Set (V (Fin g) → ℂ)} (hS : ∀ F ∈ S, periodic_eigenform_structure N Ω 1 F)
    {H : AddSubgroup (V (Fin c))} (hH : ∀ a, a ∈ H ↔ ∀ F ∈ S, F (T ((N : ℝ) • a)) = 0) (le : kernel_lattice_def T ≤ H)
    (finite : (kernel_lattice_def T).relIndex H ≠ 0) : (kernel_lattice_def T).relIndex H ≤
      tower_exponent_bound_matrix_quadratic_forms c N * (range_of_embedding c).relIndex (negation_closed_subgroup (kernel_lattice_def T)) := by
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  obtain ⟨f, L, embeds, hL, hf⟩ := h.lattice_form_decomposition sym_implies hN N₀ δ₀ fun l => mem_kernel_lattice_iff_exists_lie_lattice_element.1 (exponent l)
  obtain ⟨P, hP⟩ := h.symm_implies.lift_equiv_from_images
  let φ : V (Fin c) →+ (Fin c → ℂ) ⧸ L := (QuotientAddGroup.mk' L).comp
    (P.toLinearEquiv.toAddMonoidHom.comp (DistribSMul.toAddMonoidHom _ (N : ℝ)))
  have hφ (a) : φ a = (affine_transform Ω' ((N : ℝ) • a) : (Fin c → ℂ) ⧸ L) := hP ▸ rfl
  have ker : φ.ker = kernel_lattice_def T := AddSubgroup.ext fun a => by
    simp only [AddMonoidHom.mem_ker, hφ, QuotientAddGroup.eq_zero_iff, hL, map_smul, mem_kernel_lattice_iff_exists_lie_lattice_element,
      smul_right_inj N₁]
  have mvpoly_eq_sum_monomials_from_support (z) : ∃ a, z = affine_transform Ω' ((N : ℝ) • a) := ⟨(N : ℝ)⁻¹ • P.symm z, by simp [N₁, ← hP]⟩
  have card : (kernel_lattice_def T).relIndex H = Nat.card (H.map φ) := ker ▸ AddSubgroup.relIndex_ker ..
  have fin : (H.map φ : Set ((Fin c → ℂ) ⧸ L)).Finite := Nat.finite_of_card_ne_zero (card ▸ finite)
  refine (card.trans (Set.ncard_eq_toFinset_card _ fin)).trans_le (embeds.nat_exp_growth_bound (fun M => ?_)
    (S := {s | (fun a => s ⬝ᵥ evaluation_2 N Ω a) ∈ S}) fun z => ?_)
  · refine (h.zmodq_module_extension sym_implies hN N₀ δ₀ exponent M).imp fun Q hQ => ⟨hQ.1, hQ.2.1, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := mvpoly_eq_sum_monomials_from_support z
    obtain ⟨κ, -, hκ⟩ := hf ((N : ℝ) • a)
    rw [hκ, map_smul, eval_homogeneous_scalar_mul_gaussian_theta_transformations hQ.2.1, hQ.2.2, mul_zero]
  · obtain ⟨a, rfl⟩ := mvpoly_eq_sum_monomials_from_support z
    obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := hf ((N : ℝ) • a)
    rw [Set.Finite.mem_toFinset, ← hφ, SetLike.mem_coe, ← AddSubgroup.mem_comap, AddSubgroup.comap_map_eq, ker,
      sup_eq_left.2 le, hH, hκ]
    simp only [dotProduct_smul, smul_eq_zero_iff_right infinite_place_coefficient_data]
    refine ⟨fun k s hs => k _ hs, fun k F hF => ?_⟩
    obtain ⟨s, hs⟩ := sym_implies.matrix_image hN N₀ (F := F) (by simpa using (hS F hF).c_prime_is_valid) (by simpa using (hS F hF).period)
    obtain rfl : F = fun a => s ⬝ᵥ evaluation_2 N Ω a := hs.trans (funext fun a => by simp [dotProduct, theta_shift_identity_matrix_quadratic_forms_2 sym_implies])
    exact k s hF

end integral_lattice_embedding

theorem main_approximation_statement_as_theorem : main_approximation_statement_matrix_quadratic_forms := by
  intro g N Ω H S sym_implies hN N₀ hS hH
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have closed : IsClosed (H : Set (V (Fin g))) := by
    rw [show (H : Set _) = ⋂ F ∈ S, {x | F x = 0} from Set.ext fun x => by simp [hH]]
    exact isClosed_biInter fun F hF => isClosed_eq (hS F hF).c_prime_is_valid.continuous_2 continuous_const
  have period (l) : (N : ℝ) • lattice_span l ∈ H := (hH _).2 fun F hF => by
    simpa [sqrt_eight_lambda_eta, exp_complex_nonzero, (hH _).1 H.zero_mem F hF] using congrFun ((hS F hF).period l) 0
  let W : Submodule ℝ (V (Fin g)) :=
    { carrier := {v | ∀ t : ℝ, t • v ∈ H}
      add_mem' := fun {a b} ha hb t => smul_add t a b ▸ add_mem (ha t) (hb t)
      zero_mem' := fun t => by simp
      smul_mem' := fun s v ratio_le_sum_cross t => (smul_smul t s v).symm ▸ ratio_le_sum_cross _ }
  obtain ⟨e, he, hW⟩ := exists_projection_onto_submodule_matrix_quadratic_forms sym_implies W fun v ratio_le_sum_cross w hw t => (hH _).2 fun F hF =>
    structure_differentiable_at_zero.vanishing_under_complex_rotation_matrix_quadratic_forms_2 (hS F hF).c_prime_is_valid hw (fun s => (hH _).1 (ratio_le_sum_cross s) F hF) t
  have mem (x) : e x ∈ H := one_smul ℝ (e x) ▸ (hW _).1 (he.idempotent x) 1
  have low (l) : (N : ℝ) • (lattice_span l - e (lattice_span l)) ∈ H := by
    rw [smul_sub, ← map_smul]
    exact sub_mem (period l) (mem _)
  obtain ⟨δ, δ₀, hδ⟩ := he.idempotent_lattice_scaling fun K hK => by
    refine ((closed_subgroup_compact_intersection_finite (H := H ⊓ e.ker.toAddSubgroup)
      (closed.inter e.ker.closed_of_finiteDimensional) (fun v ratio_le_sum_cross => ((hW v).2 fun t => (ratio_le_sum_cross t).1).symm.trans ?_)
      (hK.image (continuous_const_smul (N : ℝ)))).preimage (smul_right_injective _ N₁).injOn).subset ?_
    · simpa using (ratio_le_sum_cross 1).2
    · rintro _ ⟨k, l, rfl⟩
      exact ⟨⟨low l, by simp [he.idempotent]⟩, _, k, rfl⟩
  have bounded_degree_polynomial_representation_height_integrality_etal (l) : ∃ l', δ • (LinearMap.id - e : _ →ₗ[ℝ] _) (lattice_span l) = lattice_span l' := (hδ l).elim fun l' hl =>
    ⟨(δ : ℤ) • l + (-1 : ℤ) • l', by
      rw [isogeny_addition_formula, embed_int_smul, embed_int_smul, ← hl]
      simp [sub_eq_add_neg, Nat.cast_smul_eq_nsmul]⟩
  obtain ⟨c, hc, Ω', T, hT, range⟩ := he.complement_of_idempotent_is_idempotent.range_preserving_embedding sym_implies δ₀ bounded_degree_polynomial_representation_height_integrality_etal
  obtain ⟨exponent, dual⟩ := hT.scaling_and_range_property he.complement_of_idempotent_is_idempotent δ₀ bounded_degree_polynomial_representation_height_integrality_etal range
  let H' := H.comap ((N : ℝ) • T).toAddMonoidHom
  have le : kernel_lattice_def T ≤ H' := fun a ⟨l, hl⟩ => (congrArg ((N : ℝ) • · ∈ H) hl).mp (period l)
  have finite := relative_index_nonzero_matrix_quadratic_forms_2 δ₀ (H := H')
    (closed.preimage ((N : ℝ) • T).continuous_of_finiteDimensional) (fun v ratio_le_sum_cross => by
      obtain ⟨y, hy⟩ := range.le ⟨v, rfl⟩
      have zero : T v = 0 := ((hW _).2 fun t => by simpa [H', smul_smul, N₁] using ratio_le_sum_cross (t * (N : ℝ)⁻¹)).symm.trans
        (by simp [← hy, he.idempotent])
      have form (b) : sym v b = 0 := by rw [← hT.form, zero, sym_antisymmetric_theta_exponential_symmetry, sym_zero_right, neg_zero]
      ext i
      · simpa [sym] using form (0, Pi.single i 1)
      · simpa [sym] using form (Pi.single i 1, 0)) le exponent
  have upper := hT.relative_index_bound_lattice_preimage_index_bounds_2 sym_implies hN N₀ δ₀ exponent hS (H := H') (fun a => by rw [map_smul]; exact hH _) le finite
  obtain ⟨J₀, lower⟩ := relative_index_nonzero_and_bound δ₀ hT.kernel_lattice_le_full exponent
  replace lower := lower.trans (AddSubgroup.relIndex_le_of_le_right (L := H')
    (fun b hb => (dual b hb).elim fun l hl => (congrArg ((N : ℝ) • · ∈ H) hl).mpr (low l)) finite)
  have bound : (kernel_lattice_def T).relIndex H' ≤ tower_exponent_bound_matrix_quadratic_forms g N ^ 2 := by
    refine upper.trans ((Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right ((sq _).symm.trans_le (lower.trans upper))
      (Nat.pos_of_ne_zero J₀))).trans ((sq _).symm.trans_le ?_))
    unfold tower_exponent_bound_matrix_quadratic_forms
    gcongr
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨e, he, mem, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := range.ge ⟨(N : ℝ)⁻¹ • x, rfl⟩
  replace ha : (N : ℝ) • T a = x - e x := by simp [ha, smul_sub, N₁]
  obtain ⟨d, hd⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero finite) bound
  obtain ⟨l, hl⟩ := mem_kernel_lattice_iff_exists_lie_lattice_element.1 (nsmul_mem ((kernel_lattice_def T).nsmul_relIndex_mem (K := H')
    ((congrArg (· ∈ H) ha).mpr (sub_mem hx (mem x)))) d)
  exact ⟨l, by rw [← ha, ← hl, hd, mul_nsmul, map_nsmul, map_nsmul, smul_comm (N : ℝ), smul_comm (N : ℝ)]⟩

end matrix_quadratic_forms_2
