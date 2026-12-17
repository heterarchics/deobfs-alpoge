import Proofs.galois_integral_extension
import Proofs.integral_closure_localization
import Proofs.derivation_matrix_leibniz
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.final_height_dichotomy
open Matrix MvPolynomial NumberField almost_complex_lattice_automorphic.matrix_degree_bounded Subring arithmetic_data_bundle_integral_extension_automorphism
section
variable {F : Type} [Field F] {S T Q : Subring F} {a : F} (δ : Derivation ℤ F F)
def good_tuple_structure_polynomial_representation_and_determinant_solvers (Q : Subring F) : Subring F where
  carrier := {a | a ∈ Q ∧ δ a ∈ Q}
  mul_mem' := fun ⟨a, b⟩ ⟨c, d⟩ => ⟨mul_mem a c, by rw [δ.leibniz]; exact add_mem (mul_mem a d) (mul_mem c b)⟩
  one_mem' := ⟨one_mem _, by simp⟩
  add_mem' := fun ⟨a, b⟩ ⟨c, d⟩ => ⟨add_mem a c, by rw [map_add]; exact add_mem b d⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  neg_mem' := fun ⟨a, b⟩ => ⟨neg_mem a, by rw [map_neg]; exact neg_mem b⟩
def bounded_kernel_set : Subfield F where
  carrier := {a | δ a = 0}
  mul_mem' := fun (a : δ _ = 0) (b : δ _ = 0) => by simp [a, b]
  one_mem' := δ.map_one_eq_zero
  add_mem' := fun (a : δ _ = 0) (b : δ _ = 0) => by simp [a, b]
  zero_mem' := map_zero δ
  neg_mem' := fun (a : δ _ = 0) => by simp [a]
  inv_mem' := fun _ (a : δ _ = 0) => (δ.leibniz_inv _).trans (by rw [a, smul_zero])
def conjugated_derivation_derivation_stable_subring_structure (e : F ≃+* F) : Derivation ℤ F F := .mk' (AddMonoidHom.toIntLinearMap (.mk' (fun a => e (δ (e.symm a))) (by simp)))
  fun a b => show e (δ (e.symm _)) = a * e (δ (e.symm b)) + b * e (δ (e.symm a)) by simp
variable {δ}
theorem idempotent_conjugate_inverse (h : a ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers δ Q) (i : a⁻¹ ∈ Q) : a⁻¹ ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers δ Q :=
  ⟨i, by rw [δ.leibniz_inv]; exact mul_mem (neg_mem (pow_mem i 2)) h.2⟩
theorem delta_preserves_etale_inclusion (l : S ≤ T) (e : (inclusion l).Etale) (h : ∀ s ∈ S, δ s ∈ T) (m : a ∈ T) : δ a ∈ T := by
  letI := (inclusion l).toAlgebra
  haveI : Algebra.Etale S T := RingHom.etale_algebraMap.1 e
  haveI : IsScalarTower S T F := .of_algebraMap_eq fun _ => rfl
  let d : Derivation S T (F ⧸ (1 : Submodule T F)) := .mk' ⟨⟨fun a => Submodule.Quotient.mk (δ a),
    fun a b => congrArg Submodule.Quotient.mk (δ.map_add a b)⟩, fun c x => (Submodule.Quotient.eq _).2
      (Submodule.mem_one.2 ⟨x * ⟨_, h c c.2⟩, eq_sub_of_add_eq' (δ.leibniz c x).symm⟩)⟩
    fun a b => congrArg Submodule.Quotient.mk (δ.leibniz a b)
  obtain ⟨b, k⟩ := Submodule.mem_one.1 ((Submodule.Quotient.mk_eq_zero _).1 ((d.liftKaehlerDifferential_comp_D ⟨a, m⟩).symm.trans
    (by rw [Subsingleton.elim (KaehlerDifferential.D S T _) 0, map_zero])))
  exact (show b.1 = δ a from k) ▸ b.2
variable [CharZero F]
theorem integral_element_in_adjoined_subring (l : S ≤ (bounded_kernel_set δ).toSubring) (i : IsIntegral S a) : a ∈ bounded_kernel_set δ := by
  replace i : IsIntegral (bounded_kernel_set δ) a := is_integral_mono_integral_extension_automorphism l i
  let d : Derivation (bounded_kernel_set δ) F F := .mk' ⟨δ.toLinearMap.toAddHom, fun c x => (δ.leibniz c.1 x).trans (by
    rw [show δ c.1 = 0 from c.2, smul_zero, add_zero]; rfl)⟩ δ.leibniz
  have := d.map_aeval (minpoly (bounded_kernel_set δ) a) a
  rw [minpoly.aeval, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval _ _))
theorem integral_closure_le_adjoined_subring [Algebra algebraic_closure_Q_in_C F] {O} : ring_hom_agreement_on_vanishing_elements F O ≤ (bounded_kernel_set δ).toSubring := integral_closure_le_of_mem fun c _ => integral_element_in_adjoined_subring le_rfl
  (((algebraicClosure.isAlgebraic ℚ ℂ).1 c).isIntegral.map_of_comp_eq (Rat.castHom (bounded_kernel_set δ)) (algebraMap algebraic_closure_Q_in_C F) (RingHom.ext_rat _ _))
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K} {a : W.F} {S : Subring W.F} {O : Subring ℂ} {M d : ℕ}
  {α β : sq_matrix D.n ℚ} {j j' : Fin W.n} {l N : ℕ} {H : frobenius_lift_framework.graded_structure s.N l} {b : Fin s.m} {δ : Derivation ℤ W.F W.F}
theorem kappa_maps_into (a : 𝓞 K) : W.κ a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 S := a.isIntegral.map_of_comp_eq (Int.castRingHom S) W.κ (RingHom.ext_int _ _)
theorem smul_zero_is_zero : ∀ a ∈ S ⊔ ring_hom_agreement_on_vanishing_elements W.F O, W.π α a ∈ W.pS α S ⊔ ring_hom_agreement_on_vanishing_elements W.F O :=
  sup_le (c := comap (W.π α : W.F →+* W.F) (W.pS α S ⊔ ring_hom_agreement_on_vanishing_elements W.F O))
    (fun a m => (le_sup_left : _ ≤ W.pS α S ⊔ ring_hom_agreement_on_vanishing_elements W.F O) (mem_pS_iff_exists_pi.2 ⟨a, m, rfl⟩))
    (integral_closure_le_of_mem fun c m => (le_sup_right : _ ≤ W.pS α S ⊔ ring_hom_agreement_on_vanishing_elements W.F O) (mem_span_iff_algebra_map.2 ⟨c, m, ((W.π α).commutes c).symm⟩))
variable (W j j' α O d) in
abbrev Qq : Subring W.F := W.OpSubgroupStructure (3 * d ^ 2) ⊓ W.integral_closure_subring_valuation_subring_equivalence_2 (W.S j ⊔ W.pS α (W.S j') ⊔ ring_hom_agreement_on_vanishing_elements W.F O)
variable (W j j' α) in
def to_real_block_matrix : sq_matrix s.m W.F := of fun i c => W.π α (W.d j' c ((W.π α).symm ((W.P j).t i)))
variable (A : W.main_axioms_valuation_subring_equivalence H N)
include A
theorem subst_alg_hom_apply (m : 3 ∣ M) : W.S j ⊔ W.B O M (W.i j) = W.OpSubgroupStructure M ⊓ W.integral_closure_subring_valuation_subring_equivalence_2 (W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F O) := by
  refine le_antisymm (sup_le (le_inf (A.S_le_of_three_dvd_M m) (le_sup_left.trans subset_integral_closure)) (inf_le_inf_left _ (integral_closure_monotone_of_subset A.Z_bounded_by_S_join_finite_range_eventually_constant))) fun a u => ?_
  have h1 : W.h (W.i j) j 1 ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z O (W.i j)) := eval2_mv_poly_in_S kappa_maps_into (fun l => subset_integral_closure (f_i_l_in_Z_O_i l)) _
  have n0 : (N : W.F) ≠ 0 := Nat.cast_ne_zero.2 A.fin.2.2.1.ne'
  have h0 := (A.gen j).2.1
  have g1 := mul_mem (natCast_mem _ N) h1
  have g2 := A.S_le_of_three_dvd_M m (mul_mem (natCast_mem _ N) (A.h_in_S_j (j := j) j))
  obtain ⟨n, k⟩ := integral_closure_le_adjoin_valuation_subring_equivalence g1 (sup_le (A.s_le_t_pow.2 ⟨⟨fun a => subring_le_integral_closure_integral_extension_automorphism _ (kappa_maps_into a), fun l => subring_le_integral_closure_integral_extension_automorphism _ (subset_integral_closure (f_i_l_in_Z_O_i l))⟩,
    ⟨1, by rwa [pow_one, mul_right_comm, mul_inv_cancel₀ n0, one_mul]⟩, ⟨1, by
      rw [pow_one, mul_inv_cancel_right₀ h0]; exact natCast_mem _ N⟩⟩) ((le_sup_left.trans subset_integral_closure).trans (subring_le_integral_closure_integral_extension_automorphism _))) u.2
  exact localization_le_of_inverse_in (S := W.B O M (W.i j)) ⟨g2, g1⟩ (mul_ne_zero n0 h0) le_sup_right (le_sup_left (a := W.S j) (by
    rw [mul_inv]; exact mul_mem (A.s_le_t_pow.1 le_rfl).2.1 (A.s_le_t_pow.1 le_rfl).2.2)) ⟨n, mul_mem (pow_mem g2 n) u.1, k⟩
theorem product_distribution_via_fin (m : a ∈ W.S j) : W.d j b a ∈ W.S j := (A.etale_and_subring j).2.2.2.1 b ⟨a, m⟩ ▸ ((W.P j).d b ⟨a, m⟩).2
theorem lift_matrix_invariance (e : W.frame_structure_pade_approximation_main O M) (m : a ∈ W.S j ⊔ W.B O M (W.i j)) : W.d j b a ∈ W.S j ⊔ W.B O M (W.i j) :=
  let ⟨l, e, _⟩ := e j
  delta_preserves_etale_inclusion l e (fun _ k => (sup_le (c := good_tuple_structure_polynomial_representation_and_determinant_solvers (W.d j b) _) (fun _ m => ⟨l (le_sup_left (a := W.S j) m), le_sup_left (a := W.S j) (product_distribution_via_fin A m)⟩)
    (fun x m => ⟨l (le_sup_right (a := W.S j) m), (show W.d j b x = 0 from integral_closure_le_adjoined_subring m).symm ▸ zero_mem _⟩) k).2) m
theorem d_j_b_maps_join_SS_to_join_SS (m : a ∈ W.S j ⊔ W.S j') : W.d j b a ∈ W.S j ⊔ W.S j' := delta_preserves_etale_inclusion le_sup_left
  (localization_inclusion_etale _ (A.h_alpha_nonzero positive_d (A.zeta_one_nonzero j)) (A.S_join_S_j_prime_via_vanishing_invariant le_rfl j') _) (fun _ k => le_sup_left (a := W.S j) (product_distribution_via_fin A k)) m
variable (h : multiplier_structure D D d α)
include h
theorem top_d : W.strong_etale_finite ⊤ d := ⟨A.fixed_point_neighborhood_convergence _ ⟨by have := h.1; positivity, dvd_mul_right _ _⟩, fun α k i l => (A.val d α k i l).1⟩
theorem Q_leq_hom_subgroup : W.S j ≤ Qq W O d α j j' ∧ W.pS α (W.S j') ≤ Qq W O d α j j' :=
  ⟨le_inf (A.S_le_of_three_dvd_M (dvd_mul_right _ _)) ((le_sup_left.trans le_sup_left).trans subset_integral_closure),
    le_inf (fun _ ⟨_, m, e⟩ => e ▸ A.pi_maps_into_scaled_set h (A.S_le_of_three_dvd_M dvd_rfl m)) ((le_sup_right.trans le_sup_left).trans subset_integral_closure)⟩
section
variable (o : W.strong_etale_finite O d)
include o
theorem conjugate_sandwich_eq_id (l) : W.ζ 1 l / W.ζ α (W.i j') ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.pS α (W.S j') ⊔ ring_hom_agreement_on_vanishing_elements W.F O) := by
  rw [← left_inv_2 h, ← (A.cocycle_property _ _ _ _ h (inv_integral_extension_automorphism h)).1]
  exact integral_closure_ring_hom_image (W.π α : W.F →+* W.F) (fun x m => subset_integral_closure (smul_zero_is_zero x (A.Z_bounded_by_S_join_finite_range_eventually_constant m))) (o.2 _ (inv_integral_extension_automorphism h) _ l)
theorem h_inverse_in_Qq : (W.h (W.i j) j' α)⁻¹ ∈ Qq W O d α j j' := ⟨fixed_field_inv_closed (A.h_alpha_in h), integral_closure_monotone_of_subset (sup_le_sup_right le_sup_right _) (by
  obtain ⟨e, k⟩ := A.h_alpha_formula h (W.i j) j'
  rw [k, mul_inv, ← inv_pow, inv_div, ← map_inv₀]
  exact mul_mem (pow_mem (conjugate_sandwich_eq_id A h o _) e) (subset_integral_closure (le_sup_left (a := W.pS α _) ⟨_, (A.s_le_t_pow.1 le_rfl).2.2, rfl⟩)))⟩
theorem Qq_le_localization_bound : ∃ m, Qq W O d α j j' ≤ alpha_mul_w_zero (W.S j ⊔ W.B O (3 * d ^ 2) (W.i j)) (W.h (W.i j) j' α) m := by
  have w : ∀ l, W.ζ α l / W.ζ 1 (W.i j) ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F O) := fun l => integral_closure_monotone_of_subset A.Z_bounded_by_S_join_finite_range_eventually_constant (o.2 α h _ l)
  have m : W.h (W.i j) j' α ∈ _ := eval2_mv_poly_in_S kappa_maps_into w _
  have s1 := (le_sup_left.trans subset_integral_closure).trans (subring_le_integral_closure_integral_extension_automorphism m)
  rw [subst_alg_hom_apply A (dvd_mul_right _ _)]
  exact ⟨⟨A.h_alpha_in h, m⟩, fun a u => (integral_closure_le_adjoin_valuation_subring_equivalence m (sup_le (sup_le s1 (A.pS_alpha_le_S h (A.zeta_one_nonzero j) (fun a => s1 (A.kappa_in_S_j a))
    (s1 (A.s_le_t_pow.1 le_rfl).2.1) (fun l => subring_le_integral_closure_integral_extension_automorphism _ (w l)) (inverse_in_integral_closure _))) ((le_sup_right.trans subset_integral_closure).trans (subring_le_integral_closure_integral_extension_automorphism m))) u.2).imp
      fun n k => ⟨mul_mem (pow_mem (A.h_alpha_in h) n) u.1, k⟩⟩
theorem d_entry_in_quotient_module (u : a ∈ Qq W O d α j j') : W.d j b a ∈ Qq W O d α j j' := by
  obtain ⟨m, k⟩ := Qq_le_localization_bound A h o (j := j) (j' := j')
  have l : W.S j ⊔ W.B O (3 * d ^ 2) (W.i j) ≤ Qq W O d α j j' := (subst_alg_hom_apply A (dvd_mul_right _ _)).le.trans
    (inf_le_inf_left _ (integral_closure_monotone_of_subset (sup_le_sup_right le_sup_left _)))
  have l' : _ ≤ good_tuple_structure_polynomial_representation_and_determinant_solvers (W.d j b) _ := fun _ m => ⟨l m, l (lift_matrix_invariance A o.1 m)⟩
  exact (localization_le_of_inverse_in m (A.h_alpha_nonzero h (A.zeta_one_nonzero j)) l' (idempotent_conjugate_inverse (l' m) (h_inverse_in_Qq A h o)) (k u)).2
end
theorem quotient_module_subring_bound (l : W.S j ≤ (bounded_kernel_set δ).toSubring) : Qq W ⊤ d α j j' ≤ (bounded_kernel_set δ).toSubring := by
  obtain ⟨m, k⟩ := Qq_le_localization_bound A h (top_d A h) (j := j) (j' := j')
  have l' := (subst_alg_hom_apply A (dvd_mul_right 3 (d ^ 2))).le.trans fun _ u => integral_element_in_adjoined_subring (sup_le l (integral_closure_le_adjoined_subring (O := ⊤))) u.2
  exact k.trans (localization_le_of_inverse_in m (A.h_alpha_nonzero h (A.zeta_one_nonzero j)) l' ((bounded_kernel_set δ).inv_mem (l' m)))
theorem twisted_discriminant : (of fun b i => W.d j i (W.π α ((W.P j').t b))) * to_real_block_matrix W α j j' = 1 := mul_eq_one_comm.1 (Matrix.ext fun c i => by
  obtain ⟨δ, e⟩ : ∃ δ : Derivation ℤ W.F W.F, ∀ a, δ a = W.d j i a - ∑ b, W.d j i (W.π α ((W.P j').t b)) *
      W.π α (W.d j' b ((W.π α).symm a)) := ⟨W.d j i - ∑ b, W.d j i (W.π α ((W.P j').t b)) • conjugated_derivation_derivation_stable_subring_structure (W.d j' b) (W.π α).toRingEquiv,
    fun a => congrArg (_ - ·) (evaluation_subspace.P.combine_tori _ _ a)⟩
  have k : ∀ l, W.ζ 1 l / W.ζ α (W.i j') ∈ bounded_kernel_set δ := fun l => integral_element_in_adjoined_subring (sup_le (by
    rintro _ ⟨x, m, rfl⟩
    refine (e _).trans (sub_eq_zero.2 ((((A.hk j j' d α h).1.ext i).2 ⟨x, m⟩).trans (Finset.sum_congr rfl fun b _ =>
      congrArg (_ * W.π α ·) (((A.etale_and_subring j').2.2.2.1 b _).trans (congrArg _ ((W.π α).symm_apply_apply x).symm)))))) integral_closure_le_adjoined_subring)
    (conjugate_sandwich_eq_id A h (top_d A h) l)
  have matrix_right_inverse : ∀ a, W.κ a ∈ (bounded_kernel_set δ).toSubring := fun a => integral_closure_le_adjoined_subring (A.kappa_in_valuation_subring_image ⊤ a)
  have matrix_left_inverse : ∀ l, W.f (W.i j) l ∈ (bounded_kernel_set δ).toSubring := fun l =>
    (div_div_div_cancel_right₀ (A.zeta_alpha_nonzero h (A.zeta_one_nonzero j')) _ _ ▸ div_mem (k l) (k (W.i j)) : _ / _ ∈ bounded_kernel_set δ)
  have : δ _ = 0 := A.s_le_t_pow.2 ⟨⟨matrix_right_inverse, matrix_left_inverse⟩, (bounded_kernel_set δ).inv_mem (natCast_mem _ N), (bounded_kernel_set δ).inv_mem (eval2_mv_poly_in_S matrix_right_inverse matrix_left_inverse _)⟩ ((W.P j).t c).2
  rw [e, sub_eq_zero, ← (A.etale_and_subring j).2.2.2.1, ((A.etale_and_subring j).2.1.dt i c).1] at this
  rw [Matrix.mul_apply, one_apply, Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  exact this.symm.trans ((em (i = c)).elim (fun z => by simp [z]) fun z => by simp [z, show ¬c = i from Ne.symm z]))
variable (int : evaluation_subspace.zilber_pink_proof)
include int
theorem coeq_mem_span (l : W.S j ≤ S) (l' : W.pS α (W.S j') ≤ S) (t : ∀ b, ∀ a ∈ S, W.d j b a ∈ S) (J : ∀ a b, to_real_block_matrix W α j j' a b ∈ S) (a b) :
    (W.c j j' α)⁻¹ a b ∈ S ∧ W.c j j' α a b ∈ S := ((int _ _ _ _ _ _ _ _ _ _ _ _ (A.etale_and_subring j).2.1 (A.etale_and_subring j').2.1 (A.hk j j' d α h).1
  (twisted_discriminant A h)).2 S (fun _ ⟨x, e⟩ => e ▸ l x.2) (fun _ ⟨x, e⟩ => l' ⟨x, x.2, e⟩) t J a b).symm
theorem c_entries_in_quotient_module (o : W.strong_etale_finite O d) : ∀ a b, (W.c j j' α)⁻¹ a b ∈ Qq W O d α j j' ∧ W.c j j' α a b ∈ Qq W O d α j j' :=
  coeq_mem_span A h int (Q_leq_hom_subgroup A h).1 (Q_leq_hom_subgroup A h).2 (fun _ _ => d_entry_in_quotient_module A h o) fun a b => ⟨invariant_characterization.2 fun γ m => by
    have := congrArg (·.map (W.π (map_int_to_rat γ.1))) (twisted_discriminant A h (j := j) (j' := j'))
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
    rw [show (of fun b i => W.d j i (W.π α ((W.P j').t b))).map (W.π (map_int_to_rat γ.1)) = of fun b i => W.d j i (W.π α ((W.P j').t b)) from
      Matrix.ext fun b i =>
      invariant_characterization.1 (d_entry_in_quotient_module A h o ((Q_leq_hom_subgroup A h).2 ⟨_, ((W.P j').t b).2, rfl⟩)).1 γ m] at this
    exact Matrix.ext_iff.2 (left_inv_eq_right_inv (mul_eq_one_comm.1 this) (twisted_discriminant A h)) a b,
  by
    have l : W.pS α (W.S j' ⊔ W.pS α⁻¹ (W.S j)) ≤ W.S j ⊔ W.pS α (W.S j') := map_le_iff_le_comap.2 (sup_le
      (fun x m => (le_sup_right : _ ≤ W.S j ⊔ W.pS α (W.S j')) (mem_pS_iff_exists_pi.2 ⟨x, m, rfl⟩)) (by
        rintro _ ⟨x, m, rfl⟩
        exact (le_sup_left : _ ≤ W.S j ⊔ W.pS α (W.S j')) (show W.π α (W.π α⁻¹ x) ∈ W.S j from (A.pi_inv_left_inverse h x).symm ▸ m)))
    exact integral_closure_ring_hom_image (W.π α : W.F →+* W.F) (fun x m => subset_integral_closure (sup_le_sup_right l _ (smul_zero_is_zero x m))) (d_entry_in_quotient_module A (inv_integral_extension_automorphism h) o
      ((Q_leq_hom_subgroup A (inv_integral_extension_automorphism h)).2 (mem_pS_iff_exists_pi.2 ⟨_, ((W.P j).t a).2, (W.π α).eq_symm_apply.2 (A.pi_inv_left_inverse h _)⟩))).2⟩
omit A h

theorem at_4 : ring_closure_property := fun D C s K W l H N A j j' => by
  refine ⟨fun b a u => ?_, fun γ m => ?_, fun d α h => ⟨top_d A h, fun O o => ⟨c_entries_in_quotient_module A h int o, A.h_alpha_nonzero h (A.zeta_one_nonzero j), h_inverse_in_Qq A h o,
    (Q_leq_hom_subgroup A h).2, fun a u => (Qq_le_localization_bound A h o).elim fun m k => (k u).imp fun n k => by
      rw [pow_succ' (W.h _ _ _) n, mul_assoc]; exact mul_mem m k⟩⟩⟩
  · obtain ⟨M, m, k⟩ := A.compatible_structure_canonical_family a
    exact ((subst_alg_hom_apply A m.2).le (lift_matrix_invariance A (A.fixed_point_neighborhood_convergence M m) ((subst_alg_hom_apply A m.2).ge ⟨k, u⟩))).2
  have f : ∀ a ∈ W.S j' ⊔ W.S j, W.π (map_int_to_rat γ.1) a = a := fun a u => invariant_characterization.1 (sup_le (A.S_le_of_three_dvd_M dvd_rfl) (A.S_le_of_three_dvd_M dvd_rfl) u) γ m
  refine coeq_mem_span A (unit_for m) int le_sup_left (fun _ ⟨x, u, e⟩ => le_sup_right (a := W.S j) ((e.symm.trans (A.pi_fixes_S_j_elements m u)).symm ▸ u))
    (fun _ _ => d_j_b_maps_join_SS_to_join_SS A) fun a b => ?_
  have := d_j_b_maps_join_SS_to_join_SS A (b := b) (le_sup_right (a := W.S j') ((W.P j).t a).2)
  rw [to_real_block_matrix, of_apply, (W.π _).symm_apply_eq.2 (A.pi_fixes_S_j_elements m ((W.P j).t a).2).symm, f _ this, sup_comm]
  exact this
omit int
theorem ring_hom_agreement_on_S_j (A : W.main_axioms_valuation_subring_equivalence H N) {σ u Ψ} (f : stabilizer_of_coloring K σ) (t : W.group_action_on_matroid σ u Ψ) {e e' : W.F →+* W.F} (k : ∀ a, e (W.κ a) = W.κ a)
    (k' : ∀ a, e' (W.κ a) = W.κ a) (q : ∀ l, Ψ (e (W.f (W.i j) l)) = e' (W.f (W.i j) l)) : ∀ a ∈ W.S j, Ψ (e a) = e' a := by
  have matrix_right_inverse : ∀ a, W.κ a ∈ ((Ψ.toRingHom.comp e).eqLocusField e').toSubring := fun a => by
    obtain ⟨c, p, -, r⟩ := A.entropy_bound_function a
    show Ψ (e _) = _
    rw [k, k', r]
    exact t.cs c c (p ▸ (f _ (a : K).2).symm)
  exact A.s_le_t_pow.2 ⟨⟨matrix_right_inverse, q⟩, Subfield.inv_mem _ (natCast_mem _ N), Subfield.inv_mem _ (eval2_mv_poly_in_S matrix_right_inverse q _)⟩
theorem cumulative_sum_zero_index (A : W.main_axioms_valuation_subring_equivalence H N) {σ u Ψ y y' z} (t : W.group_action_on_matroid σ u Ψ) (m : C.is_Galois_equivariant_pair σ y y' u) (e : W.set_indicator_representation y a z) : W.set_indicator_representation y' (Ψ a) (σ z) :=
  let ⟨M, k, v⟩ := A.compatible_structure_canonical_family a; (t.lv M k a).2 v y y' u z m congruent_mod_N_refl e
theorem level_monotone_under_morphism (A : W.main_axioms_valuation_subring_equivalence H N) {σ u y y'} (f : stabilizer_of_coloring K σ) (m : C.is_Galois_equivariant_pair σ y y' u) (l : W.S j ≤ W.L y) : W.S j ≤ W.L y' := fun a k => by
  obtain ⟨Ψ, t⟩ := A.act σ y y' u f m
  have := (cumulative_sum_zero_index (a := a) A t m (rel_exists_ev (C.wf _ _ _ _ m).1 ⟨a, l k⟩)).lift_zero_mem
  rwa [show Ψ a = a from ring_hom_agreement_on_S_j A f t (e := .id _) (e' := .id _) (fun _ => rfl) (fun _ => rfl) (t.fx _) a k] at this
theorem eigenvalue_uniqueness_derivation_stable_subring_structure (A : W.main_axioms_valuation_subring_equivalence H N) {y} (m : y ∈ D.X) (l : W.S j ≤ W.L y) {g g' : sq_matrix s.N ℂ} (e : g * W.E j y = g' * W.E j y) : g = g' := by
  obtain ⟨⟨k, a⟩, b, -⟩ := A.fr j y _ (exists_shift_adjusting m l)
  have : LinearMap.range (W.E j y).mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (((rank_mul_eq_right_of_isUnit_det k _
    ((isUnit_iff_isUnit_det k).1 a.1.1)).symm.trans (b k a).1.1).trans (Module.finrank_fin_fun ℂ).symm)
  refine mulVec_injective (funext fun v => ?_)
  obtain ⟨w, rfl⟩ := LinearMap.range_eq_top.1 this v
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, e]
theorem commute_conjugate_swap (int : evaluation_subspace.zilber_pink_proof) (co_exp_ad_eq_xi : period_axiom) : galois_action_on_lattices := fun D C s K W l H N A j j' σ d α β y y' u u' f h m m' span_of_algebra_map_image => by
  obtain ⟨β', h', k, -⟩ := (co_exp_ad_eq_xi D C σ d α y y' u h m).1 _ _ m'
  obtain rfl := ((co_exp_ad_eq_xi D C σ d α y y' u h m).2.1 _ _ _ _ m' span_of_algebra_map_image).1 _ k
  obtain ⟨Ψ, t⟩ := A.act σ y y' u f m
  have z := t.hk d α β' _ _ _ h h' m' span_of_algebra_map_image
  have s1 : ∀ a ∈ W.S j, Ψ a = a := ring_hom_agreement_on_S_j A f t (e := .id _) (e' := .id _) (fun _ => rfl) (fun _ => rfl) (t.fx _)
  have s2 : ∀ a ∈ W.S j', Ψ (W.π α a) = W.π β' a := ring_hom_agreement_on_S_j A f t (e := W.π α) (e' := W.π β') A.pi_fixes_kappa A.pi_fixes_kappa fun l => by
    show Ψ (W.π α _) = W.π β' _
    rw [A.pi_of_f_equals_zeta_ratio h, A.pi_of_f_equals_zeta_ratio h', ← div_div_div_cancel_right₀ (A.zeta_one_nonzero j), map_div₀, z, z, div_div_div_cancel_right₀ (A.zeta_one_nonzero j)]
  have cancellation_mod_three : ∀ b, ∀ a ∈ Qq W ⊤ d α j j', Ψ (W.d j b a) = W.d j b (Ψ a) := fun b a v => Ψ.eq_symm_apply.1 (sub_eq_zero.1
    (quotient_module_subring_bound A h (δ := W.d j b - conjugated_derivation_derivation_stable_subring_structure (W.d j b) Ψ.symm) (fun x k => sub_eq_zero.2 (Ψ.eq_symm_apply.2
      ((s1 _ (product_distribution_via_fin A k)).trans (congrArg _ (s1 x k).symm)))) v))
  have c : (W.c j j' α).map Ψ.toRingHom = W.c j j' β' := by
    have r := (A.hk j j' d α h).1
    have r' := (A.hk j j' d β' h').1
    have e1 : Ψ.toRingHom.comp (W.S j).subtype = (W.S j).subtype := RingHom.ext fun a => s1 _ a.2
    have e2 : Ψ.toRingHom.comp ((W.π α : W.F →+* W.F).comp (W.S j').subtype) = (W.π β' : W.F →+* W.F).comp (W.S j').subtype :=
      RingHom.ext fun a => s2 _ a.2
    have g_inverse_lipschitz : ∀ i a, Ψ.toRingHom (W.d j i ((W.π α : W.F →+* W.F).comp (W.S j').subtype a)) =
        W.d j i ((W.π β' : W.F →+* W.F).comp (W.S j').subtype a) := fun i a =>
      (cancellation_mod_three i _ ((Q_leq_hom_subgroup A h).2 ⟨_, a.2, rfl⟩)).trans (congrArg _ (s2 _ a.2))
    have eventually_property_c_at_top : ∀ i, ((W.c j j' α).map (W.d j i)).map Ψ.toRingHom = ((W.c j j' α).map Ψ.toRingHom).map (W.d j i) := fun i =>
      Matrix.ext fun a b => cancellation_mod_three i _ (c_entries_in_quotient_module A h int (top_d A h) a b).2
    refine (int _ _ _ _ _ _ _ _ _ _ _ _ (A.etale_and_subring j).2.1 (A.etale_and_subring j').2.1 r' (twisted_discriminant A h')).1 _ ?_
    generalize (W.π α : W.F →+* W.F).comp (W.S j').subtype = φ at *
    generalize (W.π β' : W.F →+* W.F).comp (W.S j').subtype = φ' at *
    generalize (W.S j).subtype = φ₀ at *
    generalize Ψ.toRingHom = ψ at *
    have m1 : ∀ {p q : Type} (X : Matrix p q _), (X.map φ₀).map ψ = X.map φ₀ := fun X => congrArg (X.map ·) (congrArg DFunLike.coe e1)
    have double_poly_map : ∀ {p q : Type} (X : Matrix p q _), (X.map φ).map ψ = X.map φ' := fun X => congrArg (X.map ·) (congrArg DFunLike.coe e2)
    refine ⟨r'.ext, ⟨r.lie.1.map ψ.mapMatrix, ?_⟩, ?_, fun i => ?_, ?_⟩
    · have := evaluation_subspace.P.circulant_intertwining_ring_hom_map r.lie.2 ψ
      simp only [m1, double_poly_map] at this
      exact this
    · have := congrArg (ψ ∘ ·) r.to_module_map
      simp only [evaluation_subspace.subspace_data_structure.ad, evaluation_subspace.P.ring_hom_map_matVec_mul, evaluation_subspace.P.linear_combination_commutes_with_ring_map_evaluation_lift_propagation, double_poly_map, map_comp_sub, ← Function.comp_assoc, ← RingHom.coe_comp, e1, e2] at this
      exact this
    · have := congrArg ψ.mapMatrix (r.flat i)
      rw [map_add, map_mul, map_mul, evaluation_subspace.subspace_data_structure.derivation_image, map_sum] at this
      simp only [RingHom.mapMatrix_apply, eventually_property_c_at_top, m1, Matrix.map_smul' _ _ _ ψ.map_mul, double_poly_map, g_inverse_lipschitz] at this
      exact this
    · have := congrArg (·.map ψ) r.jac
      simp only [Matrix.map_mul, m1, double_poly_map] at this
      exact this.trans (congrArg (· * _) (Matrix.ext fun b i => g_inverse_lipschitz i _))
  have c1 : ∀ a b z, W.set_indicator_representation y (W.c j j' α a b) z → W.set_indicator_representation y' (W.c j j' β' a b) (σ z) := fun a b z e => c ▸ cumulative_sum_zero_index A t m e
  refine ⟨h', c1, fun i l w e => z i l ▸ cumulative_sum_zero_index A t m e, fun g g' k l l' e => ?_⟩
  obtain ⟨c₀, p, q⟩ := (A.hk j j' d α h).2 y (C.wf _ _ _ _ m).1 l l'
  obtain ⟨c₁, p', q'⟩ := (A.hk j j' d β' h').2 y' (C.wf _ _ _ _ m).2.1 (level_monotone_under_morphism A f m l) (level_monotone_under_morphism A f m' l')
  rw [Matrix.mul_assoc, q, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at e
  rw [Matrix.mul_assoc, q', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, ← eigenvalue_uniqueness_derivation_stable_subring_structure A (C.wf _ _ _ _ m).1 l e,
    Matrix.map_mul, show c₁ = c₀.map σ from Matrix.ext fun a b => (p' a b).is_lift_unique (c1 a b _ (p a b))]
end almost_complex_lattice_automorphic.integral_extension_automorphism.final_height_dichotomy
