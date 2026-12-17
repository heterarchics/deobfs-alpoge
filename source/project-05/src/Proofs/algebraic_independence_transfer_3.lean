module
public import Proofs.transcendence_setup
public import Proofs.specialization_transcendence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.step_unconditional_bound_a
open MvPolynomial TensorProduct

private theorem algebra_map_composition_property {E B K M n : Type} [Field E] [CommRing B] [Field K] [Field M]
    [Algebra E B] [Algebra E K] [Algebra E M] (i : B →ₐ[E] K) (hi : Function.Injective i) (φ : B →ₐ[E] M)
    (β : n → B) : def_specialization E (fun l => i (β l)) (fun l => φ (β l)) := by
  intro q hq
  rw [tensor_product_transcendence_degree.aeval_alg_hom_commute] at hq ⊢
  rw [hi (hq.trans (map_zero i).symm), map_zero]

private theorem injective_transfer_with_denominator {E A K M n n' : Type} [Field E] [CommRing A] [Field K] [Field M]
    [Algebra E A] [Algebra E K] [Algebra E M] (i : A →ₐ[E] K) (hi : Function.Injective i) (φ : A →ₐ[E] M)
    (d : A) (hd : φ d ≠ 0) (w : n → A) (z : n' → A) :
    def_specialization E (Sum.elim (fun l => i (w l) / i d) fun l => i (z l))
      (Sum.elim (fun l => φ (w l) / φ d) fun l => φ (z l)) := by
  have hd' : i d ≠ 0 := fun h => hd (by rw [hi (h.trans (map_zero i).symm), map_zero])
  let B := Localization.Away d
  have hu : ∀ y : Submonoid.powers d, IsUnit (i y) := by
    rintro ⟨_, n, rfl⟩
    exact isUnit_iff_ne_zero.2 (by rw [map_pow]; exact pow_ne_zero _ hd')
  have hu' : ∀ y : Submonoid.powers d, IsUnit (φ y) := by
    rintro ⟨_, n, rfl⟩
    exact isUnit_iff_ne_zero.2 (by rw [map_pow]; exact pow_ne_zero _ hd)
  let identity_in_set : B →ₐ[E] K := IsLocalization.liftAlgHom hu
  let h_mem_adj : B →ₐ[E] M := IsLocalization.liftAlgHom hu'
  have teichmuller_le_b : ∀ a, identity_in_set (algebraMap A B a) = i a := fun a => IsLocalization.lift_eq hu a
  have h_bound_on_o : ∀ a, h_mem_adj (algebraMap A B a) = φ a := fun a => IsLocalization.lift_eq hu' a
  let generator_difference_2 : Submonoid.powers d := ⟨d, Submonoid.mem_powers d⟩
  have main_conjunction_third_group_holds : ∀ {F : Type} [Field F] [Algebra E F] (g : B →ₐ[E] F) (a : A), g (algebraMap A B d) ≠ 0 →
      g (IsLocalization.mk' B a generator_difference_2) = g (algebraMap A B a) / g (algebraMap A B d) := by
    intro F _ _ g a h
    refine eq_div_of_mul_eq h ?_
    rw [← map_mul, IsLocalization.mk'_spec]
  have h_injective_12 : Function.Injective identity_in_set := by
    refine (injective_iff_map_eq_zero identity_in_set).2 fun c hc => ?_
    obtain ⟨⟨a, y⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers d) c
    have h1 := congrArg identity_in_set (IsLocalization.mk'_spec B a y)
    rw [map_mul, hc, zero_mul, teichmuller_le_b] at h1
    rw [hi (h1.symm.trans (map_zero i).symm)]
    exact IsLocalization.mk'_zero y
  have h := algebra_map_composition_property identity_in_set h_injective_12 h_mem_adj
    (Sum.elim (fun l => IsLocalization.mk' B (w l) generator_difference_2) fun l => algebraMap A B (z l))
  convert h using 1
  · funext l
    cases l with
    | inl l => simp only [Sum.elim_inl]; rw [main_conjunction_third_group_holds identity_in_set _ (by rwa [teichmuller_le_b]), teichmuller_le_b, teichmuller_le_b]
    | inr l => simp only [Sum.elim_inr]; rw [teichmuller_le_b]
  · funext l
    cases l with
    | inl l => simp only [Sum.elim_inl]; rw [main_conjunction_third_group_holds h_mem_adj _ (by rwa [h_bound_on_o]), h_bound_on_o, h_bound_on_o]
    | inr l => simp only [Sum.elim_inr]; rw [h_bound_on_o]

private theorem tensor_product_map_injective_composed {E C L K₂ n : Type} [Field E] [Field C] [Field L] [Field K₂]
    [Algebra E C] [Algebra E L] [Algebra E K₂] (i : C →ₐ[E] K₂) (i' : L →ₐ[E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) (a : n → C) (a' : n → L) :
    Function.Injective (Algebra.TensorProduct.productMap
      (i.comp (aeval a : MvPolynomial n E →ₐ[E] C).range.val)
      (i'.comp (aeval a' : MvPolynomial n E →ₐ[E] L).range.val)) := by
  set A := (aeval a : MvPolynomial n E →ₐ[E] C).range
  let A' := (aeval a' : MvPolynomial n E →ₐ[E] L).range
  have : Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val) =
      (Algebra.TensorProduct.productMap i i').comp (Algebra.TensorProduct.map A.val A'.val) :=
    Algebra.TensorProduct.ext' fun x y => by simp
  rw [this]
  exact hi.comp (TensorProduct.map_injective_of_flat_flat A.val.toLinearMap A'.val.toLinearMap
    Subtype.val_injective Subtype.val_injective)

private theorem aeval_in_valuation_subring_mv_poly_coefficient_bounds {E K n : Type} [Field E] [Field K] [Algebra E K] (F : IntermediateField E K)
    (y : n → K) (hy : ∀ l, y l ∈ F) (p : MvPolynomial n E) : aeval y p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact F.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p l hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy l)

private theorem projective_point_unique_with_one {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : gluing_data_structure_derivation_height_main ρ} {K : Type} [Field K] [Algebra k K] {P : ω.pointed_stalk_hom K} {x y : Fin (r + 1) → K} (hx : P.compatibility_condition_extension_data_boundedness x)
    (hy : P.compatibility_condition_extension_data_boundedness y) {o : Fin (r + 1)} (hxo : x o = 1) (hyo : y o = 1) : x = y := by
  obtain ⟨u, -, rfl⟩ := hx.kernel_eq_image_pi_smul hy
  have hu : u = 1 := by simpa [hxo] using hyo
  rw [hu, one_smul]

private theorem trdeg_adjoin_le_cardinal {E L m p : Type} [Field E] [Field L] [Algebra E L]
    (v : m → L) (g : p → L) (boolean_component_weight : ∀ j, IsAlgebraic (IntermediateField.adjoin E (Set.range g)) (v j)) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range v)) ≤ Cardinal.mk p := by
  classical
  set F := IntermediateField.adjoin E (Set.range (Sum.elim v g))
  have h_boolean_weight : ∀ j, v j ∈ F := fun j => IntermediateField.subset_adjoin E _ ⟨Sum.inl j, rfl⟩
  have squared_polynomial_bound : ∀ j, g j ∈ F := fun j => IntermediateField.subset_adjoin E _ ⟨Sum.inr j, rfl⟩
  let v' : m → F := fun j => ⟨v j, h_boolean_weight j⟩
  let g' : p → F := fun j => ⟨g j, squared_polynomial_bound j⟩
  set F₀ := IntermediateField.adjoin E (Set.range g')
  have is_unit_preserved_under_ring_map : F₀.map F.val = IntermediateField.adjoin E (Set.range g) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hv' : ∀ j, IsAlgebraic F₀ (v' j) := by
    intro j
    let e : F₀ ≃+* IntermediateField.adjoin E (Set.range g) :=
      ((F₀.equivMap F.val).trans (IntermediateField.equivOfEq is_unit_preserved_under_ring_map)).toRingEquiv
    exact (isAlgebraic_ringHom_iff_of_comp_eq e (F.val : F →+* L) Subtype.val_injective
      (RingHom.ext fun _ => rfl)).1 (boolean_component_weight j)
  have hg' : ∀ j, IsAlgebraic F₀ (g' j) := fun j =>
    isAlgebraic_algebraMap (⟨g' j, IntermediateField.subset_adjoin E _ ⟨j, rfl⟩⟩ : F₀)
  have htop : IntermediateField.adjoin E (Set.range (Sum.elim v' g')) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    congr 2
    funext j
    cases j <;> rfl
  haveI : Algebra.IsAlgebraic F₀ F := by
    have hle : (⊤ : IntermediateField E F) ≤ (algebraicClosure F₀ F).restrictScalars E := by
      rw [← htop, IntermediateField.adjoin_le_iff]
      rintro _ ⟨j | j, rfl⟩
      · exact mem_algebraicClosure_iff.2 (hv' j)
      · exact mem_algebraicClosure_iff.2 (hg' j)
    exact ⟨fun a => mem_algebraicClosure_iff.1 (hle IntermediateField.mem_top)⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range g')) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  have hle : IntermediateField.adjoin E (Set.range v) ≤ F :=
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h_boolean_weight)
  calc Algebra.trdeg E (IntermediateField.adjoin E (Set.range v)) ≤ Algebra.trdeg E F :=
        trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle)
    _ ≤ Cardinal.mk (Set.range g') := Algebra.IsAlgebraic.trdeg_le_cardinalMk E (Set.range g')
    _ ≤ Cardinal.mk p := Cardinal.mk_range_le

private theorem algebraic_preserved_under_alg_hom {E L L' : Type} [Field E] [Field L] [Field L'] [Algebra E L] [Algebra E L']
    (f : L →ₐ[E] L') {s : Set L} {a : L} (h : IsAlgebraic (IntermediateField.adjoin E s) a) {s' : Set L'}
    (hs : f '' s ⊆ s') : IsAlgebraic (IntermediateField.adjoin E s') (f a) := by
  let e : IntermediateField.adjoin E s ≃+* IntermediateField.adjoin E (f '' s) :=
    (((IntermediateField.adjoin E s).equivMap f).trans
      (IntermediateField.equivOfEq (IntermediateField.adjoin_map E s f))).toRingEquiv
  have h1 : IsAlgebraic (IntermediateField.adjoin E (f '' s)) (f a) :=
    (isAlgebraic_ringHom_iff_of_comp_eq e (f : L →+* L') f.toRingHom.injective
      (RingHom.ext fun _ => rfl)).2 h
  exact IsAlgebraic.tower_top_of_subalgebra_le (A := (IntermediateField.adjoin E (f '' s)).toSubalgebra)
    (B := (IntermediateField.adjoin E s').toSubalgebra) (IntermediateField.adjoin.mono E _ _ hs) h1

section joint_entropy_with_auxiliary

variable (S : number_field_setup) {C L K₂ : Type} [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field K₂] [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂]

private theorem sum_of_solutions_lifts {K M A : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] [CommRing A] [Algebra S.E A]
    (i : A →ₐ[S.E] K) (hi : Function.Injective i) (φ : A →ₐ[S.E] M) {P Q : S.G.pointed_stalk_hom K} {p q : S.G.pointed_stalk_hom M}
    (z z' : Fin (S.r + 1) → A) (hP : P.compatibility_condition_extension_data_boundedness fun l => i (z l)) (hp : p.compatibility_condition_extension_data_boundedness fun l => φ (z l))
    (hQ : Q.compatibility_condition_extension_data_boundedness fun l => i (z' l)) (hq : q.compatibility_condition_extension_data_boundedness fun l => φ (z' l)) :
    ∃ w : Fin (S.r + 1) → A, (P + Q).compatibility_condition_extension_data_boundedness (fun l => i (w l)) ∧ (p + q).compatibility_condition_extension_data_boundedness fun l => φ (w l) := by
  obtain ⟨J, left_kernel_of_one_minus_eps, -⟩ := S.nonvanishing_extension_lemma i hi φ
  exact (left_kernel_of_one_minus_eps _ _).1 (J.add_mem ((left_kernel_of_one_minus_eps P p).2 ⟨z, hP, hp⟩) ((left_kernel_of_one_minus_eps Q q).2 ⟨z', hQ, hq⟩))

private theorem tensor_product_solution_existence (i : C →ₐ[S.E] K₂) (i' : L →ₐ[S.E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {κ : S.G.pointed_stalk_hom C}
    {unit_ball_embedding : Fin (S.r + 1) → C} (hκ : κ.compatibility_condition_extension_data_boundedness unit_ball_embedding) {orthogonal_pair_l : Fin (S.r + 1)} (unit_ball_eq_one : unit_ball_embedding orthogonal_pair_l = 1) (δ : S.G.pointed_stalk_hom L)
    {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] {X η : S.G.pointed_stalk_hom M}
    {x y : Fin (S.r + 1) → M} (hX : X.compatibility_condition_extension_data_boundedness x) (hxo : x orthogonal_pair_l = 1) (hη : η.compatibility_condition_extension_data_boundedness y) (hyo : y orthogonal_pair_l = 1)
    (hκη : κ.structure_equivalence_under_substitution S.E η) (h_shifted_bound : δ.structure_equivalence_under_substitution S.E (X - η)) :
    ∃ x₂ : Fin (S.r + 1) → K₂, (S.G.map S.homogeneous (i.restrictScalars S.k) κ +
      S.G.map S.homogeneous (i'.restrictScalars S.k) δ).compatibility_condition_extension_data_boundedness x₂ ∧ x₂ orthogonal_pair_l = 1 ∧
      def_specialization S.E (Sum.elim x₂ fun l => i (unit_ball_embedding l)) (Sum.elim x y) := by
  obtain ⟨b', ξ, gauss_embedding, left_kernel, sub_one_lt_delta, -, -, hs⟩ := h_shifted_bound.elim_2 S.homogeneous
  obtain ⟨h_alg_dependence, h_hom_2⟩ := tensor_product_transcendence_degree.algebraic_dependence_implies_homomorphism (E := S.E) unit_ball_embedding y
    ((gluing_data_structure_derivation_height_main.pointed_stalk_hom.base_change_iff_aeval_vanishing hκ hη unit_ball_eq_one hyo).1 hκη)
  obtain ⟨algebraic_dependence_implies_homomorphism_2, h_phi_ne_zero⟩ := tensor_product_transcendence_degree.algebraic_dependence_implies_homomorphism (E := S.E) ξ gauss_embedding hs
  let A := (aeval unit_ball_embedding : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] C).range
  let A' := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).range
  let iR : A ⊗[S.E] A' →ₐ[S.E] K₂ := Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val)
  have i_le_k_pow13 : Function.Injective iR := tensor_product_map_injective_composed i i' hi unit_ball_embedding ξ
  let lin_map : A ⊗[S.E] A' →ₐ[S.E] M := Algebra.TensorProduct.productMap h_alg_dependence algebraic_dependence_implies_homomorphism_2
  let z : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (⟨unit_ball_embedding l, MvPolynomial.X l, aeval_X unit_ball_embedding l⟩ : A) ⊗ₜ (1 : A')
  let z' : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (1 : A) ⊗ₜ (⟨ξ l, MvPolynomial.X l, aeval_X ξ l⟩ : A')
  have e1 : ∀ l, iR (z l) = i (unit_ball_embedding l) := fun l => by simp [iR, z]
  have e2 : ∀ l, iR (z' l) = i' (ξ l) := fun l => by simp [iR, z']
  have eval_rename_sum_inr_eq_aeval_map : ∀ l, lin_map (z l) = y l := fun l => by simp [lin_map, z, h_hom_2]
  have bounded_rational_projection_from_linear_map : ∀ l, lin_map (z' l) = gauss_embedding l := fun l => by simp [lin_map, z', h_phi_ne_zero]
  have hP : (S.G.map S.homogeneous (i.restrictScalars S.k) κ).compatibility_condition_extension_data_boundedness fun l => iR (z l) := by
    simpa only [e1, AlgHom.coe_restrictScalars'] using S.G.base_change_map_ideal_hom_spec S.homogeneous (i.restrictScalars S.k) hκ
  have hQ : (S.G.map S.homogeneous (i'.restrictScalars S.k) δ).compatibility_condition_extension_data_boundedness fun l => iR (z' l) := by
    simpa only [e2, AlgHom.coe_restrictScalars'] using S.G.base_change_map_ideal_hom_spec S.homogeneous (i'.restrictScalars S.k) left_kernel
  have hp : η.compatibility_condition_extension_data_boundedness fun l => lin_map (z l) := by simpa only [eval_rename_sum_inr_eq_aeval_map] using hη
  have hq : (X - η).compatibility_condition_extension_data_boundedness fun l => lin_map (z' l) := by simpa only [bounded_rational_projection_from_linear_map] using sub_one_lt_delta
  obtain ⟨w, hw1, exists_lift_with_decomposition⟩ := sum_of_solutions_lifts S iR i_le_k_pow13 lin_map z z' hP hp hQ hq
  rw [add_sub_cancel] at exists_lift_with_decomposition
  obtain ⟨u, -, hxu⟩ := exists_lift_with_decomposition.kernel_eq_image_pi_smul hX
  have hxl : ∀ l, x l = u * lin_map (w l) := fun l => by rw [hxu]; rfl
  have hu : u * lin_map (w orthogonal_pair_l) = 1 := (hxl orthogonal_pair_l).symm.trans hxo
  have le_mul_of_one : lin_map (w orthogonal_pair_l) ≠ 0 := right_ne_zero_of_mul_eq_one hu
  have hd : iR (w orthogonal_pair_l) ≠ 0 := fun h => le_mul_of_one (by rw [i_le_k_pow13 (h.trans (map_zero iR).symm), map_zero])
  have hspec := injective_transfer_with_denominator iR i_le_k_pow13 lin_map (w orthogonal_pair_l) le_mul_of_one w z
  have hx' : ∀ l, lin_map (w l) / lin_map (w orthogonal_pair_l) = x l := fun l => by
    rw [hxl, eq_inv_of_mul_eq_one_left hu, div_eq_mul_inv, mul_comm]
  simp only [hx', e1, eval_rename_sum_inr_eq_aeval_map] at hspec
  refine ⟨fun l => iR (w l) / iR (w orthogonal_pair_l), ?_, div_self hd, hspec⟩
  have := hw1.smul (inv_ne_zero hd)
  convert this using 1
  funext l
  simp [div_eq_mul_inv, mul_comm]

private theorem tensor_solution_in_adjoin (i : C →ₐ[S.E] K₂) (i' : L →ₐ[S.E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {κ : S.G.pointed_stalk_hom C}
    {unit_ball_embedding : Fin (S.r + 1) → C} (hκ : κ.compatibility_condition_extension_data_boundedness unit_ball_embedding) {δ : S.G.pointed_stalk_hom L} {b : Fin (S.r + 1) → L} (hb : δ.compatibility_condition_extension_data_boundedness b)
    {orthogonal_pair_l : Fin (S.r + 1)} {x₂ : Fin (S.r + 1) → K₂} (h : (S.G.map S.homogeneous (i.restrictScalars S.k) κ +
      S.G.map S.homogeneous (i'.restrictScalars S.k) δ).compatibility_condition_extension_data_boundedness x₂) (hxo : x₂ orthogonal_pair_l = 1) (l : Fin (S.r + 1)) :
    x₂ l ∈ IntermediateField.adjoin S.E (Set.range (Sum.elim (fun l => i (unit_ball_embedding l)) fun l => i' (b l))) := by
  set V := IntermediateField.adjoin S.E (Set.range (Sum.elim (fun l => i (unit_ball_embedding l)) fun l => i' (b l)))
  let A := (aeval unit_ball_embedding : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] C).range
  let A' := (aeval b : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).range
  let iR : A ⊗[S.E] A' →ₐ[S.E] K₂ := Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val)
  have i_le_k_pow13 : Function.Injective iR := tensor_product_map_injective_composed i i' hi unit_ball_embedding b
  let z : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (⟨unit_ball_embedding l, MvPolynomial.X l, aeval_X unit_ball_embedding l⟩ : A) ⊗ₜ (1 : A')
  let z' : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (1 : A) ⊗ₜ (⟨b l, MvPolynomial.X l, aeval_X b l⟩ : A')
  have hP : (S.G.map S.homogeneous (i.restrictScalars S.k) κ).compatibility_condition_extension_data_boundedness fun l => iR (z l) := by
    simpa [iR, z] using S.G.base_change_map_ideal_hom_spec S.homogeneous (i.restrictScalars S.k) hκ
  have hQ : (S.G.map S.homogeneous (i'.restrictScalars S.k) δ).compatibility_condition_extension_data_boundedness fun l => iR (z' l) := by
    simpa [iR, z'] using S.G.base_change_map_ideal_hom_spec S.homogeneous (i'.restrictScalars S.k) hb
  obtain ⟨w, hw, -⟩ := sum_of_solutions_lifts S iR i_le_k_pow13 iR z z' hP hP hQ hQ
  have hmem : ∀ c, iR c ∈ V := by
    intro c
    induction c using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem V
    | tmul a a' =>
      obtain ⟨_, p, rfl⟩ := a
      obtain ⟨_, p', rfl⟩ := a'
      simp only [iR, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply]
      show i (aeval unit_ball_embedding p) * i' (aeval b p') ∈ V
      rw [← tensor_product_transcendence_degree.aeval_alg_hom_commute, ← tensor_product_transcendence_degree.aeval_alg_hom_commute]
      exact mul_mem (aeval_in_valuation_subring_mv_poly_coefficient_bounds V _ (fun l => IntermediateField.subset_adjoin S.E _ ⟨Sum.inl l, rfl⟩) p)
        (aeval_in_valuation_subring_mv_poly_coefficient_bounds V _ (fun l => IntermediateField.subset_adjoin S.E _ ⟨Sum.inr l, rfl⟩) p')
    | add c c' hc hc' => rw [map_add]; exact add_mem hc hc'
  obtain ⟨u, -, hxu⟩ := hw.kernel_eq_image_pi_smul h
  have hxl : ∀ l, x₂ l = u * iR (w l) := fun l => by rw [hxu]; rfl
  have hu : u * iR (w orthogonal_pair_l) = 1 := (hxl orthogonal_pair_l).symm.trans hxo
  rw [hxl, eq_inv_of_mul_eq_one_left hu]
  exact mul_mem (inv_mem (hmem _)) (hmem _)

end joint_entropy_with_auxiliary

variable (S : number_field_setup) {Ω C : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω] [IsScalarTower S.E C Ω]
  [IsScalarTower S.k C Ω] {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem algebraic_independence_transfer_main_algebraic_independence_transfer_and_valuation_extension (δ : S.G.pointed_stalk_hom L) (b : Fin (S.r + 1) → L) (T : Finset (Fin (S.r + 1)))
    (hb : δ.compatibility_condition_extension_data_boundedness b) (hba : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (Set.range fun t : T => b t)) (b l))
    (single_element_monomial : S.G.pointed_stalk_hom Ω) (orthogonal_pair_l : Fin (S.r + 1)) (witt_index_inr_inr_inr_inl : Fin (S.r + 1) → Ω) (hx : single_element_monomial.compatibility_condition_extension_data_boundedness witt_index_inr_inr_inr_inl) (hxo : witt_index_inr_inr_inr_inl orthogonal_pair_l = 1)
    (T₀ : Finset (Fin (S.r + 1))) (hxi : AlgebraicIndependent S.E fun t : T₀ => witt_index_inr_inr_inr_inl t)
    (κ : S.G.pointed_stalk_hom C) (unit_ball_embedding : Fin (S.r + 1) → C) (hκ : κ.compatibility_condition_extension_data_boundedness unit_ball_embedding) (unit_ball_eq_one : unit_ball_embedding orthogonal_pair_l = 1) (t : Finset (Fin (S.r + 1)))
    (hka : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (unit_ball_embedding '' ↑(T₀ \ t))) (unit_ball_embedding l))
    (hcard : (T₀ \ t).card + T.card ≤ T₀.card)
    (hδ : δ.structure_equivalence_under_substitution S.E (single_element_monomial - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ))
    (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (X : S.G.pointed_stalk_hom M) (x : Fin (S.r + 1) → M) (hX : X.compatibility_condition_extension_data_boundedness x) (h_witness_exists : x orthogonal_pair_l = 1)
    (η : S.G.pointed_stalk_hom M) (y : Fin (S.r + 1) → M) (hκη : κ.structure_equivalence_under_substitution S.E η) (h_shifted_bound : δ.structure_equivalence_under_substitution S.E (X - η))
    (hη : η.compatibility_condition_extension_data_boundedness y) (hyo : y orthogonal_pair_l = 1) :
    def_specialization S.E (Sum.elim witt_index_inr_inr_inr_inl fun l => algebraMap C Ω (unit_ball_embedding l)) (Sum.elim x y) := by
  classical
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := tensor_product_transcendence_degree.embed_two_extensions_into_common_field S.k S.E C L
  set ι := IsScalarTower.toAlgHom S.E C Ω
  have hι : ι.restrictScalars S.k = IsScalarTower.toAlgHom S.k C Ω := AlgHom.ext fun _ => rfl
  have h_nonneg_17 := S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) hκ
  have h_card_le_2 : κ.structure_equivalence_under_substitution S.E (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ) :=
    gluing_data_structure_derivation_height_main.pointed_stalk_hom.eq_of_alg_hom_image (AlgHom.id S.E C) (fun _ _ h => h) ι unit_ball_embedding (by simpa using hκ)
      (by simpa [← hι] using h_nonneg_17)
  obtain ⟨x₂, hx₂, h_tensor_solution, hgen⟩ := tensor_product_solution_existence S i i' hi hκ unit_ball_eq_one δ hx hxo h_nonneg_17
    (by simp [unit_ball_eq_one]) h_card_le_2 hδ
  obtain ⟨x₂', hx₂', tensor_solution_bound, h_ratio_well_def⟩ := tensor_product_solution_existence S i i' hi hκ unit_ball_eq_one δ hX h_witness_exists hη hyo hκη h_shifted_bound
  obtain rfl := projective_point_unique_with_one hx₂' hx₂ tensor_solution_bound h_tensor_solution
  set g : (↥(T₀ \ t) ⊕ ↥T) → K₂ := Sum.elim (fun s => i (unit_ball_embedding s)) fun s => i' (b s)
  set F₀ := IntermediateField.adjoin S.E (Set.range g)
  have hV : IntermediateField.adjoin S.E (Set.range (Sum.elim (fun l => i (unit_ball_embedding l)) fun l => i' (b l))) ≤
      (algebraicClosure F₀ K₂).restrictScalars S.E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨l | l, rfl⟩
    · refine mem_algebraicClosure_iff.2 (algebraic_preserved_under_alg_hom i (hka l) ?_)
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨Sum.inl ⟨s, hs⟩, rfl⟩
    · refine mem_algebraicClosure_iff.2 (algebraic_preserved_under_alg_hom i' (hba l) ?_)
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨Sum.inr s, rfl⟩
  have boolean_component_weight : ∀ j, IsAlgebraic F₀ ((Sum.elim x₂' fun l => i (unit_ball_embedding l)) j) := by
    rintro (l | l)
    · exact mem_algebraicClosure_iff.1 (hV (tensor_solution_in_adjoin S i i' hi hκ hb hx₂' tensor_solution_bound l))
    · exact mem_algebraicClosure_iff.1 (hV (IntermediateField.subset_adjoin S.E _ ⟨Sum.inl l, rfl⟩))
  have bound_monotone_exponent := trdeg_adjoin_le_cardinal _ g boolean_component_weight
  have ideal_restriction_norm_bound : ((T₀.card : ℕ) : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E
      (Set.range (Sum.elim witt_index_inr_inr_inr_inl fun l => algebraMap C Ω (unit_ball_embedding l)))) := by
    set F := IntermediateField.adjoin S.E (Set.range (Sum.elim witt_index_inr_inr_inr_inl fun l => algebraMap C Ω (unit_ball_embedding l)))
    let f : T₀ → F := fun s => ⟨witt_index_inr_inr_inr_inl s, IntermediateField.subset_adjoin S.E _ ⟨Sum.inl s, rfl⟩⟩
    have hf : AlgebraicIndependent S.E f := AlgebraicIndependent.of_comp F.val hxi
    simpa using hf.cardinalMk_le_trdeg
  have ht : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range (Sum.elim x₂' fun l => i (unit_ball_embedding l)))) ≤
      Algebra.trdeg S.E (IntermediateField.adjoin S.E
        (Set.range (Sum.elim witt_index_inr_inr_inr_inl fun l => algebraMap C Ω (unit_ball_embedding l)))) := by
    refine bound_monotone_exponent.trans (le_trans ?_ ideal_restriction_norm_bound)
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_coe_finset, Cardinal.mk_coe_finset]
    exact_mod_cast hcard
  intro q hq
  exact h_ratio_well_def q (tensor_product_transcendence_degree.transcendence_degree_polynomial_vanishing_transfer _ _ hgen ht q hq)

end valuation_height_bounds_4.derivation_height_main.step_unconditional_bound_a
