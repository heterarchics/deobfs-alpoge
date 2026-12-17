import Proofs.lattice_congruence_analytic
import Proofs.weighted_homogeneous_eval
import Proofs.automorphy_lattice_sigma_equiv

namespace matrix_quadratic_forms_2

open Filter Topology MvPolynomial vanishing_ideal_cone_geometry

open private theta_structure_matrix_quadratic_forms.lattice_discrete_at_zero_matrix_quadratic_forms from Proofs.lattice_congruence_analytic

theorem periodic_analytic_lift_is_affine {D E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Δ : AddSubgroup D} {Λ : AddSubgroup E}
    (discrete : ∀ᶠ v in 𝓝 0, v ∈ Λ → v = 0) {K : Set D} (hK : IsCompact K) (cover : ∀ z, ∃ w ∈ K, z - w ∈ Δ)
    {G : D → E ⧸ Λ} (periodic : ∀ z, ∀ v ∈ Δ, G (z + v) = G z)
    (lift : ∀ w, ∃ P : D → E, AnalyticAt ℂ P w ∧ ∀ᶠ z in 𝓝 w, G z = P z) :
    ∃ T : D →L[ℂ] E, ∀ z, G z = G 0 + T z := by
  have equiv_centers {P Q : D → E} {w} (mv_polynomial_C_valid : ContinuousAt P w) (box_theta_transform : ContinuousAt Q w) (hP : ∀ᶠ z in 𝓝 w, G z = P z)
      (hQ : ∀ᶠ z in 𝓝 w, G z = Q z) : fderiv ℂ P w = fderiv ℂ Q w := by
    have m : ∀ᶠ z in 𝓝 w, P z - Q z ∈ Λ :=
      (hP.and hQ).mono fun z hz => QuotientAddGroup.eq_iff_sub_mem.1 (hz.1.symm.trans hz.2)
    rw [← fderiv_add_const (f := Q) (P w - Q w)]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [m, (tendsto_sub_nhds_zero_iff.2 (mv_polynomial_C_valid.sub box_theta_transform).tendsto).eventually discrete] with z z₁ z₂
    exact eq_add_of_sub_eq' (sub_eq_zero.1 (z₂ (Λ.sub_mem z₁ m.self_of_nhds)))
  choose P coefficient_with_base hP using lift
  have of_target (w) : (fun z => fderiv ℂ (P z) z) =ᶠ[𝓝 w] fderiv ℂ (P w) := by
    filter_upwards [(coefficient_with_base w).eventually_analyticAt, (hP w).eventually_nhds] with z z₁ z₂
    exact equiv_centers (coefficient_with_base z).continuousAt z₁.continuousAt (hP z) z₂
  have d : Differentiable ℂ fun z => fderiv ℂ (P z) z := fun w =>
    (coefficient_with_base w).fderiv.differentiableAt.congr_of_eventuallyEq (of_target w)
  obtain ⟨T, hT⟩ := d.exists_const_forall_eq_of_bounded ((hK.image d.continuous).isBounded.subset (by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw, m⟩ := cover z
    obtain ⟨v, rfl⟩ : ∃ v, z = w + v := ⟨z - w, by abel⟩
    have c : ContinuousAt (fun x => x + v) w := by fun_prop
    refine ⟨w, hw, (equiv_centers (coefficient_with_base w).continuousAt ((coefficient_with_base _).continuousAt.comp c) (hP w) ?_).trans (fderiv_comp_add_right v)⟩
    exact (c.eventually (hP (w + v))).mono fun x e => (periodic x v (by simpa using m)).symm.trans e))
  have lc : IsLocallyConstant fun z => G z - (T z : E ⧸ Λ) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_
    obtain ⟨r, r₀, hr⟩ := Metric.eventually_nhds_iff_ball.1 ((coefficient_with_base w).eventually_analyticAt.and (of_target w))
    filter_upwards [hP w, Metric.ball_mem_nhds w r₀] with z z₁ z₂
    rw [z₁, (hP w).self_of_nhds, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub]
    exact congrArg _ (Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (f := fun x => P w x - T x)
      (convex_ball w r).isPreconnected
      (fun x hx => ((hr x hx).1.differentiableAt.sub T.differentiableAt).differentiableWithinAt)
      (fun x hx => by
        rw [fderiv_fun_sub (hr x hx).1.differentiableAt T.differentiableAt, (hr x hx).2.symm.trans (hT x),
          T.fderiv, sub_self, Pi.zero_apply]) z₂ (Metric.mem_ball_self r₀))
  exact ⟨T, fun z => eq_add_of_sub_eq (by simpa using lc.apply_eq_of_preconnectedSpace z 0)⟩

variable {g : ℕ} {ι : Type} [Fintype ι] {e : galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {f : (Fin g → ℂ) → ι → ℂ} {σ : RingAut ℂ}

theorem relation_membership_characterization (h : complex_analytic_structure e Λ f) {z z' w : Fin g → ℂ} (a : sigma_equiv_mod_lattice f σ z w) : sigma_equiv_mod_lattice f σ z' w ↔ z' - z ∈ Λ := by
  obtain ⟨c, a⟩ := a
  have c₀ := sigma_equiv_scalar_nonzero h a
  have a' (i) : σ (f z i) = c * f w i := congrFun a i
  rw [← h.inj]
  refine ⟨fun ⟨b, k⟩ => ⟨σ.symm (b / c), funext fun i => σ.injective ((congrFun k i).trans ?_)⟩,
    fun ⟨b, k⟩ => ⟨σ b * c, funext fun i => by simp [k, a', mul_assoc]⟩⟩
  simp [a', ← mul_assoc, c₀]

theorem analytic_lift_of_composed_relation (h : complex_analytic_structure e Λ f) {Z W : (Fin g → ℂ) → Fin g → ℂ} (morphism_evaluation_at_points : ∀ w, sigma_equiv_mod_lattice f σ (Z w) w)
    (hW : ∀ z, sigma_equiv_mod_lattice f σ z (W z)) (y : Fin 2 → Fin g → ℂ) : ∃ P : _ → Fin g → ℂ, AnalyticAt ℂ P y ∧
      ∀ᶠ x in 𝓝 y, (W (Z (x 0) + Z (x 1)) : _ ⧸ Λ) = P x := by
  obtain ⟨p, d, hom, ne, law⟩ := h.f_is_additive h (.proj 0 + .proj 1 : (Fin 2 → Fin g → ℂ) →L[ℂ] Fin g → ℂ)
    (fun z hz => add_mem (hz 0) (hz 1)) (Z ∘ y)
  let F (x : Fin 2 → Fin g → ℂ) (i) := eval₂ (σ.toRingHom.comp e) (fun s : Σ _ : Fin 2, ι => f (x s.1) s.2) (p i)
  have vec_val_fin_to_nat_valued : Differentiable ℂ F := differentiable_pi.2 fun i => eval_differentiable_vanishing_ideal_cone_geometry _
    (v := fun (x : Fin 2 → Fin g → ℂ) (s : Σ _ : Fin 2, ι) => f (x s.1) s.2)
    (fun s => (differentiable_pi.1 h.diff s.2).comp (differentiable_apply s.1)) (p i)
  have bound_A_by_F : AnalyticAt ℂ F y := ring_automorphism_lifting.K.analytic_on_nhd_of_differentiable isOpen_univ vec_val_fin_to_nat_valued.differentiableOn y trivial
  choose c hc using morphism_evaluation_at_points
  have conj (x : Fin 2 → Fin g → ℂ) (i) : σ (eval₂ e (fun s : Σ _ : Fin 2, ι => f (Z (x s.1)) s.2) (p i)) =
      (d.prod fun j n => c (x j) ^ n) * F x i := (eval₂_comp_left σ.toRingHom e _ (p i)).trans
    (polynomial_coefficient_mapping.loc_scale _ (hom i) (x := fun j => f (x j)) (x' := fun j i => σ (f (Z (x j)) i)) fun j => hc (x j))
  clear_value F
  have value (x : Fin 2 → Fin g → ℂ) : ∃ a : ℂ, F x = a • f (W (Z (x 0) + Z (x 1))) := by
    obtain ⟨a, ha⟩ := law (Z ∘ x)
    obtain ⟨b, hb⟩ := hW (Z (x 0) + Z (x 1))
    refine ⟨(d.prod fun j n => c (x j) ^ n)⁻¹ * (σ a * b), funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq₀ (polynomial_coefficient_mapping.prod_pow_ne_zero d fun j => sigma_equiv_scalar_nonzero h (hc _)),
      ← conj, mul_assoc]
    exact (congrArg σ (congrFun ha i)).trans ((map_mul σ _ _).trans (congrArg _ (congrFun hb i)))
  have F₀ : F y ≠ 0 := fun z => ne (funext fun i => σ.injective ((conj y i).trans (by simp [z])))
  obtain ⟨a, ha⟩ := value y
  obtain ⟨P, q, coefficient_with_base, -, -, fin2_decompose⟩ := theta_structure_matrix_quadratic_forms.elim_2 ⟨h.diff, h.ne, h.injective_linear_preserves_rank, h.inj, h.compact_set_of_matrices⟩ (W (Z (y 0) + Z (y 1)))
    (left_ne_zero_of_smul (ha.symm.trans_ne F₀))
  rw [← ha] at coefficient_with_base fin2_decompose
  refine ⟨P ∘ F, coefficient_with_base.comp bound_A_by_F, ?_⟩
  filter_upwards [bound_A_by_F.continuousAt.eventually fin2_decompose, bound_A_by_F.continuousAt.eventually_ne F₀] with x k x₀
  obtain ⟨b, hb⟩ := value x
  refine QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj _ _).1 ⟨b⁻¹ * q (F x), ?_⟩)
  rw [mul_smul, Function.comp_apply, ← k ⟨_, b, hb⟩, hb,
    inv_smul_smul₀ (left_ne_zero_of_smul (hb.symm.trans_ne x₀))]

theorem existence_of_group_homomorphism_on_quotient (h : complex_analytic_structure e Λ f) (carlson_lucks_image_in_E : ∀ z, ∃ w, sigma_equiv_mod_lattice f σ z w) (mvpoly_eq_sum_monomials_from_support : ∀ w, ∃ z, sigma_equiv_mod_lattice f σ z w)
    (origin : sigma_equiv_mod_lattice f σ 0 0) : ∃ φ : _ ⧸ Λ →+ _ ⧸ Λ, ring_aut_compatibility f σ φ := by
  refine sigma_equiv_induced_homomorphism h carlson_lucks_image_in_E (fun z w z' w' a a' => ?_) fun _ _ => id
  choose W hW using carlson_lucks_image_in_E
  choose Z morphism_evaluation_at_points using mvpoly_eq_sum_monomials_from_support
  have law {z z' u} (x : Fin 2 → Fin g → ℂ) (a : sigma_equiv_mod_lattice f σ z (x 0)) (a' : sigma_equiv_mod_lattice f σ z' (x 1)) :
      sigma_equiv_mod_lattice f σ (z + z') u ↔ (W (Z (x 0) + Z (x 1)) : _ ⧸ Λ) = u := by
    rw [QuotientAddGroup.eq_iff_sub_mem]
    refine sigma_equiv_lattice_coset h ((relation_membership_characterization h (hW _)).2 ?_)
    rw [add_sub_add_comm]
    exact add_mem ((relation_membership_characterization h (morphism_evaluation_at_points _)).1 a) ((relation_membership_characterization h (morphism_evaluation_at_points _)).1 a')
  obtain ⟨C, hC, cover⟩ := h.compact_set_of_matrices
  choose r hr cover using cover
  obtain ⟨T, hT⟩ := periodic_analytic_lift_is_affine (Δ := .pi Set.univ fun _ : Fin 2 => Λ)
    (theta_structure_matrix_quadratic_forms.lattice_discrete_at_zero_matrix_quadratic_forms ⟨h.diff, h.ne, h.injective_linear_preserves_rank, h.inj, h.compact_set_of_matrices⟩) (isCompact_univ_pi fun _ => hC)
    (fun x => ⟨r ∘ x, fun j _ => hr _, fun j _ => cover _⟩)
    (fun x v ratio_le_sum_cross => (law (x + v) ((sigma_equiv_lattice_coset h (morphism_evaluation_at_points _)).2 (by simpa using ratio_le_sum_cross 0 trivial))
      ((sigma_equiv_lattice_coset h (morphism_evaluation_at_points _)).2 (by simpa using ratio_le_sum_cross 1 trivial))).1 (hW _)) (analytic_lift_of_composed_relation h morphism_evaluation_at_points hW)
  have zero := (law (u := 0) 0 origin origin).1 (by rwa [add_zero])
  have left := (law (u := w) ![w, 0] a origin).1 (by rwa [add_zero])
  have right := (law (u := w') ![0, w'] origin a').1 (by rwa [zero_add])
  rw [hT, zero, QuotientAddGroup.mk_zero, zero_add] at left right
  rw [law ![w, w'] a a', hT, zero, QuotientAddGroup.mk_zero, zero_add, QuotientAddGroup.mk_add, ← left, ← right,
    ← QuotientAddGroup.mk_add, ← map_add]
  simp

end matrix_quadratic_forms_2
