import Proofs.theta_abelian_heights
import Proofs.integral_lattice_valuation
import Proofs.teichmuller_polarization
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P.period_lift_condition
open galois_stabilizer_arithmetic group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Module

section
variable {n n' : Type} [Fintype n] [DecidableEq n]
def range_x_subset_elim_x_y (n : Type) : pair_of_rational_vectors n →ₗ[ℚ] V n := (AddMonoidHom.mk' (replace_form : pair_of_rational_vectors n → V n) fun a b =>
  Prod.ext (funext fun i => Rat.cast_add (a.1 i) (b.1 i)) (funext fun i => Rat.cast_add (a.2 i) (b.2 i))).toRatLinearMap
theorem single_cast_commutes (i k : n) : (((Pi.single i 1 : n → ℚ) k : ℚ) : ℝ) = (Pi.single i 1 : n → ℝ) k := by
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs
  exacts [Rat.cast_one, Rat.cast_zero]
theorem hb (i : n ⊕ n) : replace_form (((Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)) i) = ((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)) i := by
  rw [Basis.prod_apply, Basis.prod_apply]
  rcases i with i | i
  · simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, Pi.basisFun_apply]
    exact Prod.ext (funext (single_cast_commutes i)) (funext fun _ => Rat.cast_zero)
  · simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, Pi.basisFun_apply]
    exact Prod.ext (funext fun _ => Rat.cast_zero) (funext (single_cast_commutes i))
theorem den {M : Type} [AddCommGroup M] [Module ℝ M] (L L' : V n →ₗ[ℝ] M) (h : ∀ a, L (replace_form a) = L' (replace_form a)) (v : V n) : L v = L' v :=
  LinearMap.congr_fun (((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)).ext fun i => by rw [← hb, h]) v
theorem exists_real_linear_extension_of_rational_map (f : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n') : ∃ L : V n →ₗ[ℝ] V n', ∀ a, L (replace_form a) = replace_form (f a) := by
  obtain ⟨L, hL⟩ : ∃ L : V n →ₗ[ℝ] V n', ∀ i, L (((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)) i) = replace_form (f (((Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)) i)) :=
    ⟨((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)).constr ℝ _, Basis.constr_basis _ ℝ _⟩
  exact ⟨L, fun a => LinearMap.congr_fun (f := L.restrictScalars ℚ ∘ₗ range_x_subset_elim_x_y n) (g := range_x_subset_elim_x_y n' ∘ₗ f)
    (((Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)).ext fun i => (congrArg L (hb i)).trans (hL i)) a⟩
theorem prime_subgroup {Ω : Matrix n n ℂ} (h : symmetric_positive_definite_imaginary Ω) : ∃ P : V n ≃ₗ[ℝ] (n → ℂ), ∀ a, affine_transform Ω a = P a :=
  h.lift_equiv_from_images.elim fun P e => ⟨P.toLinearEquiv, fun a => (congrFun e a).symm⟩
theorem T_uniqueness {Ω : Matrix n n ℂ} (h : symmetric_positive_definite_imaginary Ω) {N N' : Matrix n' n ℂ} (e : ∀ a, N *ᵥ affine_transform Ω (replace_form a) = N' *ᵥ affine_transform Ω (replace_form a)) (z : n → ℂ) : N *ᵥ z = N' *ᵥ z := by
  obtain ⟨P, hP⟩ := prime_subgroup h
  obtain ⟨v, rfl⟩ := P.surjective z
  simp only [hP] at e
  exact den (N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) (N'.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) e v
end

variable {g h : ℕ}
theorem linear_form_shift {a : pair_of_rational_vectors (Fin g)} : replace_form a ∈ fiber_structure g ↔ a ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) := polarization_lattice_membership.mem_implies_exists_l.trans integral_lattice_valuation.integral_iff_image_in_lattice.symm
theorem exists_preimage_in_lattice {b : V (Fin g)} (m : b ∈ fiber_structure g) : ∃ a, replace_form a = b := by
  obtain ⟨l, rfl⟩ := polarization_lattice_membership.mem_implies_exists_l.1 m
  exact ⟨(fun i => l.1 i, fun i => l.2 i), Prod.ext (funext fun i => Rat.cast_intCast _) (funext fun i => Rat.cast_intCast _)⟩
theorem rational_in_zmultiples_implies_zero {r : ℚ} (m : ∀ q : ℚ, q * r ∈ AddSubgroup.zmultiples (1 : ℚ)) : r = 0 := by
  by_contra n
  obtain ⟨k, e⟩ := AddSubgroup.mem_zmultiples_iff.1 (m (2⁻¹ * r⁻¹))
  rw [mul_assoc, inv_mul_cancel₀ n, zsmul_one, mul_one] at e
  have : (2 * k : ℤ) = 1 := by
    have e' : ((2 * k : ℤ) : ℚ) = (1 : ℤ) := by push_cast; rw [e]; norm_num
    exact Int.cast_injective e'
  omega
theorem all_scalars_in_lattice_implies_zero {a : pair_of_rational_vectors (Fin g)} (m : ∀ q : ℚ, q • a ∈ growth_condition_transcendence_degree_bounds_6 (Fin g)) : a = 0 :=
  Prod.ext (funext fun i => rational_in_zmultiples_implies_zero fun q => (m q).1 i trivial) (funext fun i => rational_in_zmultiples_implies_zero fun q => (m q).2 i trivial)

variable {G T : Type} [AddCommGroup G] [AddCommGroup T] {Λ : AddSubgroup (Fin g → ℂ)} (u : AddSubgroup ((Fin g → ℂ) × G))
  (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (ρ : T →+ V (Fin h) ⧸ fiber_structure h)
def good_data_structure_galois_lattice_torsion (N : Matrix (Fin h) (Fin g) ℂ) (f : G → T) : Prop := ∀ z p (b : V (Fin h)), (z, p) ∈ u → affine_transform W b = N *ᵥ z → ρ (f p) = b
variable {u Ω W ρ} {e : Q →+* ℂ} {x : T → extended_index_type_sieve_bilinear_intersection_axioms (Fin h) 4 → Q} {τ : pair_of_rational_vectors (Fin h) →+ T} {π : pair_of_rational_vectors (Fin g) →+ G} {ψ : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin h)} {N : Matrix (Fin h) (Fin g) ℂ}

theorem one_2 (B : Base Λ u) {z : Fin g → ℂ} {p p' : G} (a : (z, p) ∈ u) (b : (z, p') ∈ u) : p = p' :=
  sub_eq_zero.1 (B.ker.2 _ (by rw [← sub_self z]; exact u.sub_mem a b))

theorem index_type_constructor (property_holds : hermitian_form_existence) (alg : master_axioms) (independence_transfer : direct_sum_submodule_correspondence) (B : Base Λ u) (s : symmetric_positive_definite_imaginary Ω) (s' : symmetric_positive_definite_imaginary W) (matrix_factorization_consequence : torus_embedding_data e W x τ ρ) (hπ : ∀ a, (affine_transform Ω (replace_form a), π a) ∈ u)
    (hΛ : ∀ a, affine_transform Ω a ∈ Λ → a ∈ fiber_structure g) {I : Type} [Fintype I] {y : G → I → Q} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ} (t0 : theta_function_transformation_theta_function_analytic_lattice Λ H ϑ)
    (t1 : ∀ z, ϑ z ≠ 0) (t2 : ∀ z p, (z, p) ∈ u → ∃ κ : ℂ, ϑ z = κ • (e ∘ y p)) (bound_on_bind_one_pow_height_bound_parameters : ∀ z w (κ : ℂ), ϑ z = κ • ϑ w → z - w ∈ Λ)
    (symplectic_action_implies_matrix_en : ∀ z (κ : ℂ) η, ϑ z = κ • (e ∘ η) → ∃ p, (z, p) ∈ u) (hN : ∀ a, affine_transform W (replace_form (ψ a)) = N *ᵥ affine_transform Ω (replace_form a)) (hk : ∀ a, π a = 0 → ψ a ∈ growth_condition_transcendence_degree_bounds_6 _) :
    ∃ F : G →+ T, good_data_structure_galois_lattice_torsion u W ρ N F ∧ is_regular_at_valuation_homogeneous_polynomials_3 y (x ∘ F) := by
  obtain ⟨P, hP⟩ := prime_subgroup s
  obtain ⟨P', hP'⟩ := prime_subgroup s'
  have posdef_matrix_surjectivity : ∀ z, ∃ b, affine_transform W b = z := fun z => ⟨P'.symm z, (hP' _).trans (P'.apply_symm_apply z)⟩
  have lt : ∀ l ∈ Λ, ∃ b ∈ fiber_structure h, affine_transform W b = N *ᵥ l := fun l m => by
    obtain ⟨v, rfl⟩ := P.surjective l
    rw [← hP] at m ⊢
    obtain ⟨a, rfl⟩ := exists_preimage_in_lattice (hΛ v m)
    exact ⟨_, linear_form_shift.2 (hk a (one_2 B (hπ a) ((B.ker.1 _).2 m))), hN a⟩
  obtain ⟨H', threshold_val, poly_f, -, r1⟩ := property_holds g h Λ W N s' lt
  have nz : ∀ z, threshold_val z ≠ 0 := fun z => by
    obtain ⟨b, hb⟩ := posdef_matrix_surjectivity (N *ᵥ z)
    obtain ⟨κ, var_index_eq, nat_index_eq⟩ := r1 z b hb
    rw [nat_index_eq]
    exact smul_ne_zero var_index_eq (s'.vector_x_one_ne_zero (by decide) (by decide) b)
  have family_restrict_to_inl : ∀ z b t, affine_transform W b = N *ᵥ z → ρ t = b → ∃ c : ℂ, threshold_val z = c • (e ∘ x t) := fun z b t hb a => by
    obtain ⟨κ, -, nat_index_eq⟩ := r1 z b hb
    obtain ⟨c, hc⟩ := matrix_factorization_consequence.val t b a
    exact ⟨κ * c, by rw [nat_index_eq, hc, smul_smul]⟩
  have al := alg g G e Λ u B I _ H H' ϑ threshold_val y t0 poly_f (fun z => ⟨t1 z, nz z⟩) t2 bound_on_bind_one_pow_height_bound_parameters fun z k var_index_eq m => by
    obtain ⟨v, rfl⟩ := P.surjective z
    rw [← map_nsmul, ← hP] at m
    obtain ⟨a, ha⟩ := exists_preimage_in_lattice (hΛ _ m)
    have e1 : replace_form ((k : ℚ)⁻¹ • a) = v := ((range_x_subset_elim_x_y _).map_smul _ a).trans (by
      show (k : ℚ)⁻¹ • replace_form a = v
      rw [ha, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 var_index_eq)])
    rw [← hP, ← e1]
    exact (family_restrict_to_inl _ _ _ (hN _) (matrix_factorization_consequence.tor _)).imp fun c hc => ⟨_, hc⟩
  have ex : ∀ p, ∃ t, ∀ z (b : V (Fin h)), (z, p) ∈ u → affine_transform W b = N *ᵥ z → ρ t = b := fun p => by
    obtain ⟨z₀, m₀⟩ := B.mvpoly_eq_sum_monomials_from_support p
    obtain ⟨b₀, h₀⟩ := posdef_matrix_surjectivity (N *ᵥ z₀)
    obtain ⟨κ, var_index_eq, nat_index_eq⟩ := r1 z₀ b₀ h₀
    obtain ⟨c, η, hc⟩ := al z₀ p m₀
    obtain ⟨t, ht⟩ := matrix_factorization_consequence.all b₀ (κ⁻¹ * c) η (by rw [← smul_smul, ← hc, nat_index_eq, inv_smul_smul₀ var_index_eq])
    refine ⟨t, fun z b m hb => ht.trans (QuotientAddGroup.eq.2 ?_)⟩
    obtain ⟨b', m', e'⟩ := lt (z - z₀) ((B.ker.1 _).1 (by rw [← sub_self p]; exact u.sub_mem m m₀))
    rw [mulVec_sub, ← hb, ← h₀, hP', hP', hP', ← map_sub] at e'
    rwa [neg_add_eq_sub, ← P'.injective e']
  choose F hF using ex
  have ad : ∀ p q, F (p + q) = F p + F q := fun p q => matrix_factorization_consequence.inj (by
    obtain ⟨z, m⟩ := B.mvpoly_eq_sum_monomials_from_support p
    obtain ⟨w, m'⟩ := B.mvpoly_eq_sum_monomials_from_support q
    obtain ⟨b, hb⟩ := posdef_matrix_surjectivity (N *ᵥ z)
    obtain ⟨b', hb'⟩ := posdef_matrix_surjectivity (N *ᵥ w)
    rw [map_add, hF p z b m hb, hF q w b' m' hb', hF (p + q) (z + w) (b + b') (u.add_mem m m') (by rw [mulVec_add, ← hb, ← hb', hP', hP', hP', map_add]),
      QuotientAddGroup.mk_add])
  refine ⟨AddMonoidHom.mk' F ad, fun z p b => hF p z b, independence_transfer g G e Λ u B I _ H H' ϑ y _ t0 t1 t2 symplectic_action_implies_matrix_en ⟨threshold_val, poly_f, nz, fun z p m => ?_⟩⟩
  obtain ⟨b, hb⟩ := posdef_matrix_surjectivity (N *ᵥ z)
  exact family_restrict_to_inl z b _ hb (hF p z b m hb)

theorem inj (B : Base Λ u) (s : symmetric_positive_definite_imaginary Ω) (s' : symmetric_positive_definite_imaginary W) (hπ : ∀ a, (affine_transform Ω (replace_form a), π a) ∈ u) (hΛ : ∀ a, affine_transform Ω a ∈ Λ → a ∈ fiber_structure g)
    (hN : ∀ a, affine_transform W (replace_form (ψ a)) = N *ᵥ affine_transform Ω (replace_form a)) (hk : ∀ a, ψ a ∈ growth_condition_transcendence_degree_bounds_6 _ → π a = 0) {F : G →+ T} (hF : good_data_structure_galois_lattice_torsion u W ρ N F) : Function.Injective F := by
  obtain ⟨P, hP⟩ := prime_subgroup s
  obtain ⟨P', hP'⟩ := prime_subgroup s'
  obtain ⟨χ, hχ⟩ := ψ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a z => all_scalars_in_lattice_implies_zero fun q => linear_form_shift.1 (hΛ _ ((B.ker.1 _).1 (by
    rw [← hk (q • a) (by rw [map_smul, z, smul_zero]; exact zero_mem _)]
    exact hπ _))))
  obtain ⟨L, hL⟩ := exists_real_linear_extension_of_rational_map ψ
  obtain ⟨M, hM⟩ := exists_real_linear_extension_of_rational_map χ
  refine (injective_iff_map_eq_zero F).2 fun p z => ?_
  obtain ⟨w, m⟩ := B.mvpoly_eq_sum_monomials_from_support p
  obtain ⟨v, rfl⟩ := P.surjective w
  have e1 : affine_transform W (L v) = N *ᵥ P v := (hP' _).trans (den (P'.toLinearMap ∘ₗ L) (N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) (fun a => by
    show P' (L (replace_form a)) = N *ᵥ P (replace_form a)
    rw [hL, ← hP', hN, hP]) v)
  have e2 : M (L v) = v := den (M ∘ₗ L) LinearMap.id (fun a => by
    show M (L (replace_form a)) = replace_form a
    rw [hL, hM]
    exact congrArg replace_form (LinearMap.congr_fun hχ a)) v
  have phi_preserves_sum_condition := hF _ p _ m e1
  rw [z, map_zero] at phi_preserves_sum_condition
  have bounded_rational_projection_from_linear_map := (QuotientAddGroup.eq_zero_iff _).1 phi_preserves_sum_condition.symm
  obtain ⟨a, ha⟩ := exists_preimage_in_lattice bounded_rational_projection_from_linear_map
  rw [← ha, hM] at e2
  subst e2
  rw [hL] at bounded_rational_projection_from_linear_map
  rw [← hP] at m
  exact (one_2 B m (hπ _)).trans (hk _ (linear_form_shift.1 bounded_rational_projection_from_linear_map))

theorem computable_binary_composition_computable_function_closure_5 (B : Base Λ u) (s : symmetric_positive_definite_imaginary Ω) (hπ : ∀ a, (affine_transform Ω (replace_form a), π a) ∈ u) (hΛ : ∀ a, affine_transform Ω a ∈ Λ → a ∈ fiber_structure g) {M : Matrix (Fin g) (Fin g) ℂ}
    {a : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin g)} (h : ∀ b, (M *ᵥ affine_transform Ω (replace_form b), π (a b)) ∈ u) (b : pair_of_rational_vectors (Fin g)) : affine_transform Ω (replace_form (a b)) = M *ᵥ affine_transform Ω (replace_form b) := by
  obtain ⟨P, hP⟩ := prime_subgroup s
  obtain ⟨D, hD⟩ : ∃ D : pair_of_rational_vectors (Fin g) →ₗ[ℚ] V (Fin g), ∀ b, P (D b) = M *ᵥ affine_transform Ω (replace_form b) - affine_transform Ω (replace_form (a b)) :=
    ⟨(P.symm.toLinearMap ∘ₗ M.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap).restrictScalars ℚ ∘ₗ range_x_subset_elim_x_y _ - range_x_subset_elim_x_y _ ∘ₗ a, fun b => by
      show P (P.symm (M *ᵥ P (replace_form b)) - replace_form (a b)) = _
      rw [map_sub, P.apply_symm_apply, hP, hP]⟩
  have m : ∀ b, D b ∈ fiber_structure g := fun b => hΛ _ ((B.ker.1 _).1 (by rw [hP, hD, ← sub_self (π (a b))]; exact u.sub_mem (h b) (hπ _)))
  obtain ⟨c, hc⟩ := exists_preimage_in_lattice (m b)
  have c0 : c = 0 := all_scalars_in_lattice_implies_zero fun q => linear_form_shift.1 (by
    have e1 : replace_form (q • c) = D (q • b) := ((range_x_subset_elim_x_y _).map_smul q c).trans (by rw [map_smul, ← hc]; rfl)
    rw [e1]
    exact m _)
  have d0 : D b = 0 := by rw [← hc, c0]; exact (range_x_subset_elim_x_y _).map_zero
  exact (sub_eq_zero.1 (by rw [← hD, d0, map_zero])).symm

end theta_abelian_variety_heights.P.period_lift_condition
