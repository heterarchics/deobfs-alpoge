module
public import Proofs.jacobian_recursive_id
public import Proofs.transcendence_basis_derivations_4
public import Proofs.derivation_extension_kernel
public import Proofs.iterate_dependence_bounds
public import Proofs.multiplicative_height_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.iterated_approximation_valuations.regularity_lift_condition
open NumberField Height Module MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding schanuel_main_existence_2

variable {γ k : Type} [Fintype γ] [Field k] [CharZero k] {r : ℕ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {Y : Type} [Fintype Y] {n : ℕ}

abbrev index_type_resolution_approximation_system (γ : Type) (r : ℕ) (Y : Type) (n : ℕ) : Type := (γ ⊕ Fin (r + 1)) ⊕ (Y × Fin n)

def specialization_set (c : γ → k) (ξ : Fin (r + 1) → K) (y : Y → Fin n → K) : index_type_resolution_approximation_system γ r Y n → K :=
  Sum.elim (Sum.elim (fun j => algebraMap k K (c j)) ξ) fun p => y p.1 p.2

def image_of_e_as_finset (U : Finset γ) (T : Finset (Fin (r + 1))) (Y : Type) (n : ℕ) : Finset (index_type_resolution_approximation_system γ r Y n) :=
  (U.disjSum T).map ⟨Sum.inl, Sum.inl_injective⟩

def field_index_equiv (U : Finset γ) (T : Finset (Fin (r + 1))) (Y : Type) (n : ℕ) : U ⊕ T ≃ image_of_e_as_finset U T Y n :=
  Equiv.ofBijective (fun a => ⟨.inl (Sum.map Subtype.val Subtype.val a), by cases a <;> simp [image_of_e_as_finset]⟩) (by
    constructor
    · intro a b h
      have h' := congrArg Subtype.val h
      cases a <;> cases b <;>
        simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h' <;>
        first | exact absurd h' id | (congr 1; exact Subtype.ext h')
    · rintro ⟨x, hx⟩
      simp only [image_of_e_as_finset, Finset.mem_map, Finset.mem_disjSum, Function.Embedding.coeFn_mk] at hx
      obtain ⟨x, (⟨j, hj, rfl⟩ | ⟨t, ht, rfl⟩), rfl⟩ := hx
      · exact ⟨.inl ⟨j, hj⟩, rfl⟩
      · exact ⟨.inr ⟨t, ht⟩, rfl⟩)

variable {c : γ → k} {ξ : Fin (r + 1) → K} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem piecewise_eq_combined_on_equiv (y : Y → Fin n → K) (a : U ⊕ T) :
    specialization_set c ξ y (field_index_equiv U T Y n a) = vars_avoiding_subgroup c U ξ T a := by
  cases a <;> rfl

theorem piecewise_map_factors_through_equiv (y : Y → Fin n → K) :
    (fun t : image_of_e_as_finset U T Y n => specialization_set c ξ y t) = vars_avoiding_subgroup c U ξ T ∘ (field_index_equiv U T Y n).symm := by
  funext t
  obtain ⟨a, rfl⟩ := (field_index_equiv U T Y n).surjective t
  simp [piecewise_eq_combined_on_equiv]

private theorem height_rename_injective_number_field_approximation_and_witt_vectors {g : ℕ} {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using h.2

theorem invariant_under_equiv_aeval_homogeneous_invariance {g : ℕ} {τ τ' R : Type} [CommRing R] {v : τ → R} (e : τ' ≃ τ) {x : R}
    (h : bounded_dependence_with_constant g v x) : bounded_dependence_with_constant g (v ∘ e) x := by
  obtain ⟨H, h0, hb, he⟩ := h
  have hf : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, fun h => h0 (rename_injective _ hf (by simpa using h)),
    height_rename_injective_number_field_approximation_and_witt_vectors hf hb, ?_⟩
  have hc : (fun o : Option τ' => o.elim x (v ∘ e)) ∘ Option.map e.symm = fun o => o.elim x v := by
    funext o
    cases o <;> simp
  rw [aeval_rename, hc, he]

theorem algebraic_independent_adjoin_algebraic {τ : Type} {v : τ → K} (frame_derivative_formula : AlgebraicIndependent ℚ v) {e : ℕ} {x : K}
    (hx : bounded_dependence_with_constant e v x) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range v)) x := by
  obtain ⟨q_cross_term, hp0, hpx⟩ := has_nat_size.coefficient_norm_and_ball_containment.approximant_is_algebraic frame_derivative_formula hx
  let f : Algebra.adjoin ℚ (Set.range v) →+* IntermediateField.adjoin ℚ (Set.range v) :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range v))).toRingHom
  have hf : Function.Injective f := Subalgebra.inclusion_injective _
  refine ⟨q_cross_term.map f, (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  convert hpx using 2
  exact RingHom.ext fun _ => rfl

private theorem derivation_sum_linearity {β : Type} (d : β → Derivation ℚ K K) (s : Finset β) (a : β → K) (x : K) :
    (∑ b ∈ s, a b • d b) x = ∑ b ∈ s, a b * d b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

private theorem ring_hom_preserves_one_discriminant_height_main {F : Type} [Field F] (z : pointed_stalk_hom K F) : z.val 1 = 1 := by
  rw [pointed_stalk_hom.val, dif_pos z.A.one_mem]
  exact map_one z.φ

variable {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ} {o : Fin (r + 1)}

theorem geodesic_point_bound {G : ℕ → ℕ} (hL : has_nat_size.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) {Φ : ω.good_basis_structure_derivation_height_main o ξ}
    (hT : Φ.n = T.card) (hind : AlgebraicIndependent ℚ (vars_avoiding_subgroup c U ξ T)) (y : Y → Fin Φ.n → K)
    (hy0 : ∀ f m, y f m ≠ 0) {m : ℕ}
    (hm : Fintype.card (index_type_resolution_approximation_system γ r Y Φ.n) + 2 ≤ m)
    (log_height_upper_bound_height_bounds_and_monotonicity : ∀ i, bounded_dependence_with_constant m (vars_avoiding_subgroup c U ξ T) (specialization_set c ξ y i)) :
    ∃ (P : diophantine_approximation_height_bounds.Pair) (coordinate_projection_probabilistic_independence_bounds : Fin P.n → Fin (P.M + 1)) (emb : P.K →+* K) (e : Fin P.n ≃ U ⊕ T)
      (u : Y → Fin P.n → P.K) (σ : T ≃ Fin Φ.n),
      Function.Injective emb ∧ pair_good_condition (G m) P coordinate_projection_probabilistic_independence_bounds ∧ constructible_set_conclusion_bundle.pair_orthogonality_condition P coordinate_projection_probabilistic_independence_bounds ∧
      (∀ i, emb (P.x (coordinate_projection_probabilistic_independence_bounds i)) = vars_avoiding_subgroup c U ξ T (e i)) ∧
      (∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom K F),
        logHeight (fun b => z.val (emb (P.x b))) ≤ ∑ i, logHeight₁ (z.val (specialization_set c ξ y i))) ∧
      (∀ f s, bounded_rational_expression 1 P.x (u f s)) ∧
      (∀ f s, (∃ j : U, emb (u f s) = algebraMap k K (c j)) ∨ ∃ m, emb (u f s) = y f m) ∧
      ∀ f, jacobian_determinant_height_and_valuation_bounds Φ (y f) = (Matrix.of fun i' i => Φ.D i (ξ (σ.symm i'))).det *
        (∏ j : U, algebraMap k K (c j)) * emb (P.determinant_ratio (u f)) := by
  classical
  haveI := height_and_valuation_bounds.scalar_tower_rat_k_K (k := k) (K := K)
  have hrange : Set.range (fun t : image_of_e_as_finset U T Y Φ.n => specialization_set c ξ y t) = Set.range (vars_avoiding_subgroup c U ξ T) := by
    rw [piecewise_map_factors_through_equiv, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  have alg_indep_eval : AlgebraicIndependent ℚ fun t : image_of_e_as_finset U T Y Φ.n => specialization_set c ξ y t := by
    rw [piecewise_map_factors_through_equiv]
    exact hind.comp _ (field_index_equiv U T Y Φ.n).symm.injective
  have h_algebra_map_eq_5 : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (vars_avoiding_subgroup c U ξ T))) (specialization_set c ξ y i) :=
    fun i => algebraic_independent_adjoin_algebraic hind (log_height_upper_bound_height_bounds_and_monotonicity i)
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : image_of_e_as_finset U T Y Φ.n => specialization_set c ξ y t))
      (specialization_set c ξ y i) := by
    rw [hrange]
    exact h_algebra_map_eq_5
  obtain ⟨shift_deriv, h_matrix_identity_2⟩ := exists_map_global (specialization_set c ξ y) (image_of_e_as_finset U T Y Φ.n) alg_indep_eval halg
  have h_bounded_dep_13 : ∀ i, bounded_dependence_with_constant m (fun t : image_of_e_as_finset U T Y Φ.n => specialization_set c ξ y t) (specialization_set c ξ y i) := fun i => by
    rw [piecewise_map_factors_through_equiv]
    exact invariant_under_equiv_aeval_homogeneous_invariance (field_index_equiv U T Y Φ.n).symm (log_height_upper_bound_height_bounds_and_monotonicity i)
  have theta_in_nonunits := height_bound_for_independent_family hL hG (specialization_set c ξ y) (image_of_e_as_finset U T Y Φ.n) shift_deriv m hm alg_indep_eval h_bounded_dep_13
  have hypothesis_name : ∀ i, specialization_set c ξ y i ≠ 0 →
      ((pad_with_one (specialization_set c ξ y) ((Fintype.equivFin (index_type_resolution_approximation_system γ r Y Φ.n) i).succ) : _) : K) = specialization_set c ξ y i := by
    intro i hi
    simp [pad_with_one, cons_one_nonzero_or_one, nonzero_or_one_schanuel_main_existence, hi]
  have h_generic : ∀ s, specialization_set c ξ y ((image_of_e_as_finset U T Y Φ.n).equivFin.symm s) =
      vars_avoiding_subgroup c U ξ T ((field_index_equiv U T Y Φ.n).symm ((image_of_e_as_finset U T Y Φ.n).equivFin.symm s)) :=
    fun s => congrFun (piecewise_map_factors_through_equiv y) _
  have h_weak_diff : ∀ s, specialization_set c ξ y ((image_of_e_as_finset U T Y Φ.n).equivFin.symm s) ≠ 0 := fun s => by
    rw [h_generic]; exact hind.ne_zero _
  have group_morphism_eq_of_hom_eq : ∀ s, ∃ D : Derivation ℚ K K, ∀ x : gen (specialization_set c ξ y),
      D (algebraMap (gen (specialization_set c ξ y)) K x) = algebraMap (gen (specialization_set c ξ y)) K (shift_deriv s x) :=
    fun s => derivation_extension_and_kernel_structure.extend_derivation_C_to_K (shift_deriv s)
  choose approximation_admissibility h_diff_det using group_morphism_eq_of_hom_eq
  have eval_orthogonality : ∀ s' s, approximation_admissibility s (specialization_set c ξ y ((image_of_e_as_finset U T Y Φ.n).equivFin.symm s')) = if s' = s then 1 else 0 := by
    intro s' s
    have h := congrArg (algebraMap (gen (specialization_set c ξ y)) K) (h_matrix_identity_2 s' s)
    have hx : algebraMap (gen (specialization_set c ξ y)) K ((pair_instance_from_basis (specialization_set c ξ y) shift_deriv).x (index_map_x (image_of_e_as_finset U T Y Φ.n) s')) =
        specialization_set c ξ y ((image_of_e_as_finset U T Y Φ.n).equivFin.symm s') := hypothesis_name _ (h_weak_diff s')
    have h2 := (h_diff_det s ((pair_instance_from_basis (specialization_set c ξ y) shift_deriv).x (index_map_x (image_of_e_as_finset U T Y Φ.n) s'))).trans h
    rw [hx] at h2
    rw [h2]
    by_cases hs : s' = s
    · rw [if_pos hs]
      exact (congrArg (algebraMap (gen (specialization_set c ξ y)) K) (if_pos hs)).trans (map_one _)
    · rw [if_neg hs]
      exact (congrArg (algebraMap (gen (specialization_set c ξ y)) K) (if_neg hs)).trans (map_zero _)
  set e : Fin (image_of_e_as_finset U T Y Φ.n).card ≃ U ⊕ T := (image_of_e_as_finset U T Y Φ.n).equivFin.symm.trans (field_index_equiv U T Y Φ.n).symm
    with he
  have h_eval_eq_12 : ∀ s, specialization_set c ξ y ((image_of_e_as_finset U T Y Φ.n).equivFin.symm s) = vars_avoiding_subgroup c U ξ T (e s) := h_generic
  have h_joint_transcendence : ∀ a b, approximation_admissibility (e.symm b) (vars_avoiding_subgroup c U ξ T a) = if a = b then 1 else 0 := by
    intro a b
    have h := eval_orthogonality (e.symm a) (e.symm b)
    rw [h_eval_eq_12, Equiv.apply_symm_apply] at h
    rw [h]
    exact if_congr e.symm.injective.eq_iff rfl rfl
  have hchain : ∀ i (x : K), IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (vars_avoiding_subgroup c U ξ T))) x →
      Φ.D i x = ∑ t : T, Φ.D i (ξ t) * approximation_admissibility (e.symm (.inr t)) x := by
    intro i x hx
    let diophantine_approx_class : Derivation ℚ K K := (Φ.D i).restrictScalars ℚ - ∑ a : U ⊕ T, Φ.D i (vars_avoiding_subgroup c U ξ T a) • approximation_admissibility (e.symm a)
    have h_norm_bound_6 : diophantine_approx_class x = 0 := by
      refine derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure (E := ℚ) (C := K) (K := K) diophantine_approx_class ?_ hx
      rintro _ ⟨a, rfl⟩
      simp only [diophantine_approx_class, Derivation.sub_apply, derivation_sum_linearity, h_joint_transcendence, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Derivation.coe_restrictScalars, sub_self]
    have h : Φ.D i x - ∑ a, Φ.D i (vars_avoiding_subgroup c U ξ T a) * approximation_admissibility (e.symm a) x = 0 := by
      rw [← derivation_sum_linearity]
      exact h_norm_bound_6
    rw [sub_eq_zero.1 h, Fintype.sum_sum_type]
    simp [vars_avoiding_subgroup]
  obtain ⟨σ₀⟩ : Nonempty (T ≃ Fin Φ.n) := ⟨Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT])⟩
  obtain ⟨u, h_u_exists_2⟩ : ∃ u : Y → Fin (image_of_e_as_finset U T Y Φ.n).card → gen (specialization_set c ξ y), u = fun f s =>
      pad_with_one (specialization_set c ξ y) ((Fintype.equivFin (index_type_resolution_approximation_system γ r Y Φ.n)
        (Sum.elim (fun j : U => Sum.inl (Sum.inl j.1)) (fun t : T => Sum.inr (f, σ₀ t)) (e s))).succ) := ⟨_, rfl⟩
  have hc0 : ∀ j : U, algebraMap k K (c j) ≠ 0 := fun j => hind.ne_zero (.inl j)
  have hu : ∀ f s, algebraMap (gen (specialization_set c ξ y)) K (u f s) =
      Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) (e s) := by
    intro f s
    obtain ⟨a, ha⟩ : ∃ a, e s = a := ⟨_, rfl⟩
    rw [h_u_exists_2]
    dsimp only
    rw [ha]
    cases a with
    | inl j =>
      simp only [Sum.elim_inl, IntermediateField.algebraMap_apply]
      exact hypothesis_name (Sum.inl (Sum.inl j.1)) (hc0 j)
    | inr t =>
      simp only [Sum.elim_inr, IntermediateField.algebraMap_apply]
      exact hypothesis_name (Sum.inr (f, σ₀ t)) (show y f (σ₀ t) ≠ 0 from hy0 f (σ₀ t))
  refine ⟨pair_instance_from_basis (specialization_set c ξ y) shift_deriv, index_map_x (image_of_e_as_finset U T Y Φ.n), algebraMap (gen (specialization_set c ξ y)) K, e, u, σ₀,
    (algebraMap (gen (specialization_set c ξ y)) K).injective, theta_in_nonunits, h_matrix_identity_2, fun i => (hypothesis_name _ (h_weak_diff i)).trans (h_eval_eq_12 i),
    ?_, ?_, ?_, ?_⟩
  ·
    intro F _ _ z
    refine (bounded_height_framework.V.homogeneous_aeval_and_localization.log_height_le_sum_log_height_one_height_bounds_valuations _).trans ?_
    rw [Fin.sum_univ_succ]
    have h0 : algebraMap (gen (specialization_set c ξ y)) K ((pair_instance_from_basis (specialization_set c ξ y) shift_deriv).x 0) = 1 := by
      show cons_one_nonzero_or_one (specialization_set c ξ y) 0 = 1
      simp [cons_one_nonzero_or_one]
    erw [h0]
    rw [ring_hom_preserves_one_discriminant_height_main, logHeight₁_one, zero_add]
    refine le_of_eq_of_le (Equiv.sum_comp (Fintype.equivFin (index_type_resolution_approximation_system γ r Y Φ.n)) (fun b =>
      logHeight₁ (z.val (algebraMap (gen (specialization_set c ξ y)) K ((pair_instance_from_basis (specialization_set c ξ y) shift_deriv).x b.succ))))).symm
      (Finset.sum_le_sum fun i _ => ?_)
    by_cases hi : specialization_set c ξ y i = 0
    · have h1 : algebraMap (gen (specialization_set c ξ y)) K
          ((pair_instance_from_basis (specialization_set c ξ y) shift_deriv).x ((Fintype.equivFin (index_type_resolution_approximation_system γ r Y Φ.n)) i).succ) = 1 := by
        show cons_one_nonzero_or_one (specialization_set c ξ y) ((Fintype.equivFin (index_type_resolution_approximation_system γ r Y Φ.n)) i).succ = 1
        simp [cons_one_nonzero_or_one, nonzero_or_one_schanuel_main_existence, hi]
      rw [h1, ring_hom_preserves_one_discriminant_height_main, logHeight₁_one]
      exact zero_le_logHeight₁ _
    · exact le_of_eq (congrArg (fun x => logHeight₁ (z.val x)) (hypothesis_name i hi))
  ·
    intro f s
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin ((pair_instance_from_basis (specialization_set c ξ y) shift_deriv).M + 1), u f s = (pair_instance_from_basis (specialization_set c ξ y) shift_deriv).x b₀ :=
      ⟨(Fintype.equivFin (index_type_resolution_approximation_system γ r Y Φ.n)
        (Sum.elim (fun j : U => Sum.inl (Sum.inl j.1)) (fun t : T => Sum.inr (f, σ₀ t)) (e s))).succ,
        by rw [h_u_exists_2]; rfl⟩
    refine ⟨X b₀, 1, ⟨by simp, by rw [support_X]; simp⟩, ⟨by simp, by simp⟩, by simp, ?_⟩
    rw [hb₀, map_one, one_mul, aeval_X]
  ·
    intro f s
    have h := hu f s
    obtain ⟨a, ha⟩ : ∃ a, e s = a := ⟨_, rfl⟩
    rw [ha] at h
    cases a with
    | inl j => exact .inl ⟨j, h⟩
    | inr t => exact .inr ⟨σ₀ t, h⟩
  ·
    intro f
    have nonvanishing_log_representation : algebraMap (gen (specialization_set c ξ y)) K ((pair_instance_from_basis (specialization_set c ξ y) shift_deriv).determinant_ratio (u f)) =
        (Matrix.of fun a b : U ⊕ T => approximation_admissibility (e.symm b)
          (Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a) /
          Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a).det := by
      show algebraMap (gen (specialization_set c ξ y)) K (Matrix.of fun i j => shift_deriv j (u f i) / u f i).det = _
      rw [RingHom.map_det]
      conv_lhs => rw [← Matrix.det_submatrix_equiv_self e.symm]
      congr 1
      ext a b
      have h1 := hu f (e.symm a)
      rw [Equiv.apply_symm_apply] at h1
      simp only [Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀]
      rw [← h1]
      exact congrArg (· / _) (h_diff_det (e.symm b) (u f (e.symm a))).symm
    have h_claim : (Matrix.of fun a b : U ⊕ T => approximation_admissibility (e.symm b)
          (Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a) /
          Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a).det =
        (∏ j : U, (algebraMap k K (c j))⁻¹) *
          (Matrix.of fun t t' : T => approximation_admissibility (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det := by
      set N := Matrix.of fun a b : U ⊕ T => approximation_admissibility (e.symm b)
          (Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a) /
          Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a with hN
      have h12 : N.toBlocks₁₂ = 0 := by
        ext j t
        have h := h_joint_transcendence (.inl j) (.inr t)
        simp only [vars_avoiding_subgroup, Sum.elim_inl] at h
        simp [N, Matrix.toBlocks₁₂, h]
      have hd_one_one : N.toBlocks₁₁ = Matrix.diagonal fun j : U => (algebraMap k K (c j))⁻¹ := by
        ext j j'
        have h := h_joint_transcendence (.inl j) (.inl j')
        simp only [vars_avoiding_subgroup, Sum.elim_inl] at h
        by_cases hj : j = j'
        · subst hj
          simp [N, Matrix.toBlocks₁₁, h]
        · simp [N, Matrix.toBlocks₁₁, h, hj]
      have blocks_eq : N.toBlocks₂₂ = Matrix.of fun t t' : T => approximation_admissibility (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t) := by
        ext t t'
        simp [N, Matrix.toBlocks₂₂]
      rw [← Matrix.fromBlocks_toBlocks N, h12, Matrix.det_fromBlocks_zero₁₂, hd_one_one, blocks_eq, Matrix.det_diagonal]
    have tuple_product_eq : jacobian_determinant_height_and_valuation_bounds Φ (y f) =
        (Matrix.of fun t t' : T => approximation_admissibility (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det *
          (Matrix.of fun i' i => Φ.D i (ξ (σ₀.symm i'))).det := by
      have hB : (Matrix.of fun m i' : Fin Φ.n => approximation_admissibility (e.symm (.inr (σ₀.symm i'))) (y f m) / y f m) =
          (Matrix.of fun t t' : T => approximation_admissibility (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).submatrix σ₀.symm σ₀.symm := by
        ext m i'
        simp
      rw [← Matrix.det_submatrix_equiv_self σ₀.symm
        (Matrix.of fun t t' : T => approximation_admissibility (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)), ← hB, ← Matrix.det_mul]
      unfold jacobian_determinant_height_and_valuation_bounds
      congr 1
      ext m i
      simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [hchain i (y f m) (h_algebra_map_eq_5 (.inr (f, m))), Finset.sum_div, ← σ₀.symm.sum_comp]
      refine Finset.sum_congr rfl fun i' _ => ?_
      ring
    have H_product_rule : (∏ j : U, algebraMap k K (c j)) * ∏ j : U, (algebraMap k K (c j))⁻¹ = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ => mul_inv_cancel₀ (hc0 j)
    have key : jacobian_determinant_height_and_valuation_bounds Φ (y f) = (Matrix.of fun i' i => Φ.D i (ξ (σ₀.symm i'))).det *
        (∏ j : U, algebraMap k K (c j)) * ((∏ j : U, (algebraMap k K (c j))⁻¹) *
          (Matrix.of fun t t' : T => approximation_admissibility (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det) := by
      rw [tuple_product_eq]
      calc _ = (Matrix.of fun i' i => Φ.D i (ξ (σ₀.symm i'))).det *
            (((∏ j : U, algebraMap k K (c j)) * ∏ j : U, (algebraMap k K (c j))⁻¹) *
              (Matrix.of fun t t' : T => approximation_admissibility (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det) := by
            rw [H_product_rule]; ring
        _ = _ := by ring
    rw [← h_claim, ← nonvanishing_log_representation] at key
    exact key

end valuation_height_bounds_3.derivation_height_main.iterated_approximation_valuations.regularity_lift_condition
