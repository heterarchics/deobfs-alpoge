import Proofs.weighted_homogeneous_vanishing
import Proofs.scheme_morphism_evaluation
import Proofs.galois_evaluation_ideal
import Proofs.lattice_analytic_vanishing
import Proofs.teichmuller_polarization
import Proofs.galois_lattice_decomp
import Proofs.discrete_kernel_section
import Proofs.fg_subalgebra_separation

namespace sigma_decomposition_and_lattice.J

open Matrix galois_stabilizer_arithmetic group_action_lifting group_action_lifting.T vanishing_ideal_cone_geometry ring_automorphism_lifting.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : intermediate_field_Q_galois_stabilizer_arithmetic}
  {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

open CategoryTheory AlgebraicGeometry Limits kz_exponential_property MonoidalCategory CartesianMonoidalCategory MonObj in
theorem algebraic_eigenspace_decomposition {F k G J : Type} [Field F] [Field k] [IsAlgClosed k] [CharZero k] (i : F →+* k)
    (hi : ∀ z : k, IsAlgebraic i.fieldRange z) [Finite J] [AddCommGroup G] {x : G → J → k}
    (h : T_structure x) (ρ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (Set.range i) → G →+ G)
    (hρ : ∀ g a, ∃ c : k, (fun j => g.1 (x a j)) = c • x (ρ g a)) (law : Sub (RingHom.id k) x) :
    ∃ (A : proper_integral_group_object_galois_stabilizer_arithmetic F) (c : affine_cover_data_vanishing_ideal_cone_geometry A.X J) (Θ : kz_exponential_property.tree_truncation_data A i ≃+ G), ∀ P, c.solution_point_data P.additive_spec_hom_left_component (x (Θ P)) := by
  let _ := i.toAlgebra
  have : CharZero F := i.charZero
  have : Algebra.IsAlgebraic F k := ⟨fun z => (hi z).ringHom_of_comp_eq
    i.rangeRestrictFieldEquiv.symm (RingHom.id k) (RingEquiv.injective _) (RingHom.ext fun y =>
      congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply y))⟩
  have : IsAlgClosure F k := ⟨inferInstance, this⟩
  have : IsGalois F k := IsAlgClosure.isGalois F k
  let f : (k ≃ₐ[F] k) → galois_stabilizer_arithmetic.stabilizer_of_fixed_point (Set.range i) := fun g => ⟨g.toRingEquiv, by
    rintro _ ⟨y, rfl⟩
    exact g.commutes y⟩
  have char_coeff_map_range : ∀ g a, ∃ u : k, u ≠ 0 ∧ (fun j => g.1 (x a j)) = u • x (ρ g a) :=
    fun g a => (hρ g a).imp fun u hu => ⟨fun z => h.ne a (funext fun j => by
      simpa [z] using congrFun hu j), hu⟩
  have zmod_to_int_lift : ∀ (g : k ≃ₐ[F] k) a, ρ (f g) (ρ (f g.symm) a) = a := fun g a => by
    obtain ⟨u, -, hu⟩ := char_coeff_map_range (f g.symm) a
    obtain ⟨v, -, boolean_component_weight⟩ := char_coeff_map_range (f g) (ρ (f g.symm) a)
    refine (h.inj _ _ (g u * v) (funext fun j => ?_)).symm
    have := congrArg g (congrFun hu j)
    rw [Pi.smul_apply, smul_eq_mul, map_mul] at this
    rw [mul_smul, ← boolean_component_weight]
    exact (g.apply_symm_apply _).symm.trans this
  have product_cardinality_term : ∀ (g : k ≃ₐ[F] k) a, ∃ u : k, u ≠ 0 ∧ (fun j => g (x (ρ (f g.symm) a) j)) = u • x a :=
    fun g a => by
      have := char_coeff_map_range (f g) (ρ (f g.symm) a)
      rwa [zmod_to_int_lift] at this
  obtain ⟨X, _, _, c, θ, h₁, -⟩ := existence_of_proper_geometrically_integral_scheme (k := F) h fun g a => ⟨_, hρ (f g) a⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := proper_integral_finite_type_tensor X X
  obtain ⟨_, _⟩ := proper_integral_finite_type_tensor (X ⊗ X) X
  have extended_model : ∀ (T : Over (Spec (.of F))) [LocallyOfFiniteType T.hom],
      dense_in_closed_open ((·.left) '' (Set.univ : Set (spec i ⟶ T))) := fun T _ => by
    rw [Set.image_univ]
    exact alg_closed_surjectivity_vanishing_ideal_cone_geometry _ T
  have existence_of_lattice_with_height_bound := galois_equiv_independence_transfer (k := F) law fun g a => ⟨(ρ (f g.symm) a.1, ρ (f g.symm) a.2), fun j => by
    fin_cases j
    · exact product_cardinality_term g a.1
    · exact product_cardinality_term g a.2, by
    simpa only [← map_sub] using (product_cardinality_term g (a.1 - a.2)).imp fun _ h => h.2⟩
  obtain ⟨s, hs⟩ := morphism_gluing_existence c (extended_model (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (difference_vanishing_on_open h₁ ![fst X X, snd X X] existence_of_lattice_with_height_bound P.1).imp fun _ a => a.imp fun _ b => ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ : ∃ z : 𝟙_ (Over (Spec (.of F))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne 0)
    choose y hy using fun l => IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := F)
      (x 0 l / x 0 j)).2 fun g => by
        obtain ⟨u, u0, hu⟩ := char_coeff_map_range (f g) 0
        rw [map_div₀]
        rw [map_zero] at hu
        exact (congrArg₂ (· / ·) (congrFun hu l) (congrFun hu j)).trans (mul_div_mul_left _ _ u0))
    have a := h₁ (θ.symm 0)
    rw [Equiv.apply_symm_apply] at a
    obtain ⟨Q, -, hQ⟩ := affine_cover_data_vanishing_ideal_cone_geometry.solution_point_data.nsmul_map_descent c (RingHom.id F) (algebraMap F k) (P := θ.symm 0)
      (x := y) (a.smul.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
        simp [hy, div_eq_inv_mul, Units.smul_def]⟩)
    have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
    refine ⟨Over.homMk Q.left w, ?_⟩
    rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
      Equiv.apply_symm_apply]
  obtain ⟨grp, hg⟩ := group_object_from_subtraction θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => away_ring_hom_ext (extended_model X) fun P _ => e P) fun f g e => away_ring_hom_ext (extended_model _) fun P _ => e P
  exact ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨Additive.toMul.trans θ, hg⟩, h₁⟩

open MvPolynomial in
theorem normed_eigenspace_decomposition {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype J] {Λ : AddSubgroup E} {X : E → J → ℂ} (h : T_analytic_structure (RingHom.id ℂ) Λ X) :
    ∃ (A : proper_integral_group_object_galois_stabilizer_arithmetic ℂ) (c : affine_cover_data_vanishing_ideal_cone_geometry A.X J) (u : E →+ kz_exponential_property.tree_truncation_data A (RingHom.id ℂ)), Function.Surjective u ∧
      u.ker = Λ ∧ ∀ z, c.solution_point_data (u z).additive_spec_hom_left_component (X z) := by
  have o : ∀ z : E, ∃ c : ℂ, c ≠ 0 ∧ X z = c • X (z : E ⧸ Λ).out := fun z =>
    ((h.inj _ _).2 (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' _).symm)).imp
      fun c e => ⟨fun k => h.ne z (by simp [e, k]), e⟩
  have v : ∀ p : MvPolynomial J ℂ, (∀ (a : E ⧸ Λ) (c : ℂ), eval (c • X a.out) p = 0) →
      ∀ z (c : ℂ), eval (c • X z) p = 0 := fun p k z c => by
    obtain ⟨d, -, e⟩ := o z
    rw [e, smul_smul, k]
  obtain ⟨A, c, Θ, k⟩ := algebraic_eigenspace_decomposition (G := E ⧸ Λ) (x := fun a => X a.out) (RingHom.id ℂ)
    (fun z => isAlgebraic_algebraMap (⟨z, z, rfl⟩ : (RingHom.id ℂ).fieldRange))
    ⟨fun _ => h.ne _, fun a b c e => by
      rw [← a.out_eq', ← b.out_eq']
      exact QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj _ _).1 ⟨c, e⟩), fun y hy H => by
      obtain ⟨z, c, e⟩ := h.shift_flow_instance hy fun p d hp k => H p fun a c =>
        (eval_homogeneous_scaling_vanishing_ideal_cone_geometry_3 hp (RingHom.id ℂ) c _).trans (by rw [k, mul_zero])
      obtain ⟨d, -, e'⟩ := o z
      exact ⟨z, c * d, by rw [e, mul_smul, ← e']⟩, fun p q H => by
      by_contra! k
      obtain ⟨⟨a, c, ceiling_quotient_formula⟩, b, d, degree_formula_local_embedding_approximation⟩ := k
      obtain ⟨z, -, c, -, -, e⟩ := h.irreducible_of_monic_mod_maximal ⟨_, c, ceiling_quotient_formula⟩ ⟨_, d, degree_formula_local_embedding_approximation⟩
      exact e (v _ H z c)⟩ (fun _ => AddMonoidHom.id _)
    (fun g a => ⟨1, funext fun j => (g.2 _ ⟨_, rfl⟩).trans (one_mul _).symm⟩) fun a₀ => by
      obtain ⟨p, d, p1, p2, two_pow_le_ack_three⟩ := h.f_is_additive (J := Fin 2) (.proj 0 - .proj 1)
        (fun z k => sub_mem (k 0) (k 1)) fun j => (![a₀.1, a₀.2] j).out
      refine ⟨p, d, p1, p2, fun a => ?_⟩
      obtain ⟨c, e⟩ := two_pow_le_ack_three fun j => (![a.1, a.2] j).out
      obtain ⟨c', -, e'⟩ := o (a.1.out - a.2.out)
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at e'
      exact ⟨c * c', e.trans (by rw [mul_smul, ← e']; rfl)⟩
  refine ⟨A, c, Θ.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' Λ),
    Θ.symm.surjective.comp (QuotientAddGroup.mk'_surjective Λ), AddSubgroup.ext fun z =>
      Θ.symm.map_eq_zero_iff.trans (QuotientAddGroup.eq_zero_iff z), fun z => ?_⟩
  obtain ⟨d, d0, e⟩ := o z
  have := k (Θ.symm z)
  rw [Θ.apply_symm_apply] at this
  exact this.smul.2 ⟨Units.mk0 d d0, e⟩

theorem lattice_membership_equivalence_galois_lattice_decomposition (h : symmetric_positive_definite_imaginary Ω) (k : ∀ a, affine_transform Ω a ∈ Λ ↔ a ∈ polarization_lattice g) : is_lattice Λ := by
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  rw [← hP] at k
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, top_unique ?_⟩
  · refine isOpen_induced_iff.2 ⟨{z | ‖P.symm z‖ < 1}, isOpen_lt (by fun_prop) continuous_const,
      Set.ext fun ⟨z, hz⟩ => ⟨fun e => ?_, fun e => by simp [show z = 0 from congrArg Subtype.val e]⟩⟩
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨l, rfl⟩ := polarization_lattice_membership.mem_implies_exists_l.1 ((k a).1 hz)
    have e' : ‖energy_vector l‖ < 1 := by simpa using e
    have z : ∀ n : ℤ, ‖(n : ℝ)‖ < 1 → (n : ℝ) = 0 := fun n c => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at c
      simp [c]
    exact Subtype.ext (P.map_eq_zero_iff.2 (Prod.ext
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e'))
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e'))))
  · rw [← (((Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))).map P.toLinearEquiv).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i | i, rfl⟩ <;> refine (k _).2 (polarization_lattice_membership.mem_implies_exists_l.2 ?_)
    · exact ⟨(Pi.single i 1, 0), by ext j <;> simp [energy_vector, Pi.single_apply]⟩
    · exact ⟨(0, Pi.single i 1), by ext j <;> simp [energy_vector, Pi.single_apply]⟩

open CategoryTheory in
theorem ring_aut_lattice_existence (h : symmetric_positive_definite_imaginary Ω) (σ : RingAut ℂ) : ∃ Λ G, analytic_group_data Ω σ Λ (polarization_lattice g) G := by
  obtain ⟨Λ, k, joint_vanishing_ideal⟩ := exists_perfect_closure_with_property h
  obtain ⟨A, c, u₀, u1, rfl, witt_vector_generator_root_height_bounds_3_2⟩ := normed_eigenspace_decomposition joint_vanishing_ideal
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  obtain ⟨n, ⟨C⟩⟩ := kz_exponential_property.standard_etale_charts.exists_standard_etale_chart A
  obtain ⟨u, hu, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := kz_exponential_property.standard_etale_charts.surjective_discrete_kernel_section C (σ : ℂ →+* ℂ)
  let m := kz_exponential_property.tree_truncation_data.map A (i := RingHom.id ℂ) (σ : ℂ →+* ℂ) rfl
  have m1 : Function.Injective m := kz_exponential_property.map_injective_for_fields A _ rfl
  have double_poly_map : Function.Surjective m := fun Q =>
    ⟨kz_exponential_property.tree_truncation_data.map A (σ.symm : ℂ →+* ℂ) (RingHom.ext σ.symm_apply_apply) Q, kz_exponential_property.tree_truncation_data.ext (by
      change kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec _ ≫ kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec _ ≫ Q.additive_spec_hom_left_component = Q.additive_spec_hom_left_component
      rw [← CategoryTheory.Category.assoc, ← AlgebraicGeometry.Spec.map_comp,
        ← CommRingCat.ofHom_comp, RingEquiv.comp_symm, CommRingCat.ofHom_id,
        AlgebraicGeometry.Spec.map_id, CategoryTheory.Category.id_comp])⟩
  have km : (m.comp u₀).ker = u₀.ker := AddSubgroup.ext fun z => map_eq_zero_iff m m1
  obtain rfl : n = g := by
    have a := (kz_exponential_property.fg_subalgebra_separation.nsmul_surjective_and_kernel_card hu ceiling_quotient_formula degree_formula_local_embedding_approximation two_ne_zero).2
    have b := (kz_exponential_property.fg_subalgebra_separation.nsmul_surjective_and_kernel_card (u := m.comp u₀) (double_poly_map.comp u1) (km ▸ (lattice_membership_equivalence_galois_lattice_decomposition h k).1)
      (km ▸ (lattice_membership_equivalence_galois_lattice_decomposition h k).2) two_ne_zero).2
    have := Nat.pow_right_injective le_rfl (a.symm.trans b)
    simpa using this
  let ψ := (m.comp u₀).comp (P : V (Fin n) →+ Fin n → ℂ)
  refine ⟨u.ker, (u.comp (.fst _ _)).eqLocus (ψ.comp (.snd _ _)), h, ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩,
    ⟨le_rfl, 1, one_ne_zero, fun l hl => by rwa [one_smul]⟩,
    fun z => (((double_poly_map.comp u1).comp P.surjective) (u z)).imp fun _ => Eq.symm, fun a => hu (ψ a),
    fun z => ?_, fun a => ?_, fun x => ?_⟩
  · exact ⟨fun e => Eq.trans e ψ.map_zero, fun e => Eq.trans e ψ.map_zero.symm⟩
  · rw [← k, ← km, ← hP]
    exact ⟨fun e => Eq.trans (Eq.symm e) u.map_zero, fun e => u.map_zero.trans (Eq.symm e)⟩
  obtain ⟨y, j, hj, -⟩ := c.local_ring_point_factorization_exists (u x).additive_spec_hom_left_component
  refine ⟨fun z b => kz_exponential_property.ev (u z).additive_spec_hom_left_component (c.U j) (c.t j b), ?_⟩
  filter_upwards [(unit_shift_lemma x _ (c.t j j) hj).1] with z hz
  refine ⟨differentiableAt_pi.2 fun b => (unit_shift_lemma z _ (c.t j b) hz).2, fun a e => ?_⟩
  have e' : (u z).additive_spec_hom_left_component = kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec (σ : ℂ →+* ℂ) ≫ (u₀ (P a)).additive_spec_hom_left_component := congrArg kz_exponential_property.tree_truncation_data.additive_spec_hom_left_component e
  have := (e' ▸ (witt_vector_generator_root_height_bounds_3_2 (P a)).map c (σ : ℂ →+* ℂ)).adjoin_subalgebra c j
  rw [h.gaussian_power_formula, ← hP]
  generalize ex _ = t
  refine ⟨σ t * σ (discrete_gaussian_lattice 4 Ω (P a) j), funext fun b => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact congrArg _ (this.2 (this.1.1 hz) b)

end sigma_decomposition_and_lattice.J
