import Proofs.homogeneous_polynomial_iteration
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_bounded_freeness.matrix_bound_from_data
open MvPolynomial IntermediateField Filter reduction_valuation_roth E291425 ENNReal ultrafilter_limit_structure_reduction_valuation_roth Matrix
noncomputable section
variable {σ : ultrafilter_limit_structure_reduction_valuation_roth} {Ω : Type} [Field Ω] [CharZero Ω] [Algebra Ω σ.Q]

theorem existence_of_derivations_for_transcendental (Φ : smooth_nonvanishing_theta_structure ℚ Ω) {a : Ω} (ha : ¬ IsAlgebraic ℚ a) {L ι : Type} [Field L] [CharZero L] [Algebra Ω L] [Finite ι]
    (z : ι → L) (alg : Algebra.IsAlgebraic (adjoin Ω (Set.range z)) L) :
    ∃ (n : ℕ) (D : Fin (n + 1) → Derivation ℚ L L) (y : Fin (n + 1) → L), dual_transcendence_basis_transcendence_bounded_freeness ℚ D y ∧ ∀ i, y i ∈ adjoin Ω (Set.range z) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = Set.range (algebraMap Ω L ∘ Φ.b) ∪ Set.range z := ⟨_, rfl⟩
  have s1 : ∀ a ∈ S, a ∈ (adjoin ℚ S).toSubfield := fun a h => subset_adjoin ℚ S h
  have s2 : ∀ c, c ∈ (adjoin ℚ S).toSubfield.comap (algebraMap Ω L) := fun c => adjoin_valuation_bound (Ω := ℚ) (s := Set.range Φ.b) _
    (fun q => SubfieldClass.ratCast_mem _ q) (Set.forall_mem_range.2 fun i => s1 _ (hS.ge (Or.inl ⟨i, rfl⟩))) (Φ.top.ge mem_top)
  have le : (adjoin Ω (Set.range z)).toSubfield ≤ (adjoin ℚ S).toSubfield := fun c hc =>
    adjoin_valuation_bound (Ω := Ω) (s := Set.range z) (adjoin ℚ S).toSubfield s2 (fun c h => s1 _ (hS.ge (Or.inr h))) hc
  obtain ⟨n, y, tb, hy⟩ := finite_set_contains_transcendence_basis_homogeneous_iteration_valuation (K := ℚ) (s := S) (((Set.finite_range _).union (Set.finite_range z)).subset hS.le)
    ⟨fun c => (alg.isAlgebraic c).ringHom_of_comp_eq (S := adjoin ℚ S)
      (Subfield.inclusion le) (RingHom.id L) (RingHom.injective _) rfl⟩
  cases n with
  | zero =>
    exact (ha ((isAlgebraic_algHom_iff (algebraMap Ω L).toRatAlgHom (algebraMap Ω L).injective).1
      ((tb.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic _))).elim
  | succ n =>
    choose D hD using fun a => existence_derivation_with_specified_values tb fun b => if a = b then 1 else 0
    refine ⟨n, D, y, ⟨tb, hD⟩, fun i => ?_⟩
    obtain ⟨j, h⟩ | h := hS.le (hy i)
    · rw [← h]; exact IntermediateField.algebraMap_mem _ (Φ.b j)
    · exact subset_adjoin _ _ h

abbrev wt (Φ : smooth_nonvanishing_theta_structure ℚ Ω) {L : Type} [Field L] [Algebra Ω L] {l m : ℕ} (b : Fin l → Ω) (c w ν : ℕ) (z : Fin m → Fin (Φ.M + 1) → L)
    (O : ValuationSubring L) : O.ValueGroup :=
  max 1 (value_group_of_family O (algebraMap Ω L ∘ b)) ^ (c * Φ.δ ^ ν) * ∏ i, value_group_of_family O ((primrec_fst_of_tuple Φ.F)^[ν] (z i)) ^ w
theorem main_valuation_bound_theorem_homogeneous_iteration_valuation (loc : hypothesis_b_height_bound_dynamical_systems) (Φ : smooth_nonvanishing_theta_structure ℚ Ω) {L τ : Type} [Field L] [IsAlgClosed L] [CharZero L] [Algebra Ω L] [Fintype τ] {l m n : ℕ}
    (b : Fin l → Ω) (c w ν : ℕ) {z : Fin m → Fin (Φ.M + 1) → L} {D : Fin (n + 1) → Derivation ℚ L L} {y : Fin (n + 1) → L}
    (main_result_3_2 : dual_transcendence_basis_transcendence_bounded_freeness ℚ D y) (E : IntermediateField Ω L) (hy : ∀ i, y i ∈ E) (h_z_mem_e : ∀ i j, z i j ∈ E) (zero_mem_I : ∀ i, Φ.I ≤ witt_ideal Ω (z i))
    (z0 : ∀ i ν, (primrec_fst_of_tuple Φ.F)^[ν] (z i) ≠ 0) (g : τ → L) (next_n_formula : ∀ J, g J ∈ E) (hg : ∀ J, is_regular_at_valuation_homogeneous_polynomials_3 D (g J) (Φ.δ ^ ν) (wt Φ b c w ν z)) :
    ∃ U : Finset (Fin (n + 1) → L), (∀ u ∈ U, normalized_jacobian_ratio D u ≠ 0 ∧ ∀ i, u i ∈ E) ∧ ∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) →
      ∃ u ∈ U, (∀ i, O.valuation (u i) = 1) ∧ value_group_of_family O g ^ Φ.δ ^ ν ≤ O.valuation (normalized_jacobian_ratio D u) ^ Φ.δ ^ ν *
        (wt Φ b c w ν z O * max 1 (value_group_of_family O (algebraMap Ω L ∘ Fin.append Φ.b b)) ^ Φ.δ ^ ν) := by
  obtain ⟨l₁, s, s0, weight_function_algebraic_independence_transformed_family, hs⟩ : uniform_valuation_realizable E (wt Φ b c w ν z) :=
    ((uniform_valuation_realizable.opt (a := algebraMap Ω L ∘ b) fun i => E.algebraMap_mem (b i)).pow (c * Φ.δ ^ ν)).mul
      (uniform_valuation_realizable.prod_2 (fun i => (uniform_valuation_realizable.of_le_pow_two (z0 i ν) (iterated_transform_in_adjoin E Φ.F ν (h_z_mem_e i))).pow w) Finset.univ)
  obtain ⟨l₂, s', -, h_finset_prod, hs'⟩ := uniform_valuation_realizable.prod_2 (fun i => (uniform_valuation_realizable.of_le_pow_two (a := z i) (z0 i 0) (h_z_mem_e i)).pow w) Finset.univ
  obtain ⟨U, hU, hO⟩ := loc ℚ L n D y main_result_3_2 (E.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q) (Φ.δ ^ ν) _ _ _ _
    (g ∘ (Fintype.equivFin τ).symm) s s' (algebraMap Ω L ∘ Fin.append Φ.b b) hy (fun i => next_n_formula ((Fintype.equivFin τ).symm i)) weight_function_algebraic_independence_transformed_family h_finset_prod
    (fun i => E.algebraMap_mem (Fin.append Φ.b b i)) (pow_pos (two_pos.trans_le Φ.two) ν) s0
    (fun i O u h => (hg ((Fintype.equivFin τ).symm i) O u h).trans_eq (congrArg _ (hs O).symm)) fun O h1 h2 => by
      have h3 : value_group_of_family O (algebraMap Ω L ∘ b) ≤ 1 :=
        Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (by simpa using h2 (Fin.natAdd _ i))
      simp only [hs, hs', wt]
      rw [max_eq_left h3, one_pow, one_mul, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => by
        rw [iterate_valuation_power Φ O (fun q => by simpa using h1 q) (fun i => by simpa using h2 (Fin.castAdd _ i)) ν _ (zero_mem_I i),
          pow_right_comm]
  exact ⟨U, hU, fun O h => by simpa only [hs, valuation_invariant_under_equiv] using hO O h⟩
theorem push (Φ : smooth_nonvanishing_theta_structure ℚ Ω) {L Q τ : Type} [Field L] [Field Q] [Algebra Ω L] [Algebra Ω Q] [Fintype τ] {l l' m : ℕ}
    (e : L →ₐ[Ω] Q) (b : Fin l → Ω) (b' : Fin l' → Ω) (c w ν A : ℕ) (z : Fin m → Fin (Φ.M + 1) → L) (η j : L) (v : τ → L)
    (O : ValuationSubring Q) {O' : ValuationSubring L} (hO : O' = O.comap e.toRingHom)
    (h : value_group_of_family O' (η • v) ^ A ≤ O'.valuation j ^ A * (wt Φ b c w ν z O' * max 1 (value_group_of_family O' (algebraMap Ω L ∘ b')) ^ A)) :
    (∀ u, O'.valuation u = 1 → O.valuation (e u) = 1) ∧ O.valuation (e η ^ A) * value_group_of_family O (e ∘ v) ^ A ≤ O.valuation (e j) ^ A *
      (wt Φ b c w ν (fun i => e ∘ z i) O * max 1 (value_group_of_family O (algebraMap Ω Q ∘ b')) ^ A) := by
  subst hO
  obtain ⟨φ, eval_alg_hom, alg_hom_def⟩ := valuation_group_monotone_hom e.toRingHom O
  have b_prime_decomposition : ∀ {ι : Type} (b : ι → Ω), e.toRingHom ∘ algebraMap Ω L ∘ b = algebraMap Ω Q ∘ b := fun b =>
    _root_.funext fun i => e.commutes _
  refine ⟨fun u hu => (alg_hom_def u).symm.trans (by rw [hu, map_one]), ?_⟩
  replace h := eval_alg_hom h
  rw [sup_valuation_mul] at h
  simp only [wt, map_pow, map_mul, map_prod, eval_alg_hom.map_max, map_one, alg_hom_def, valuation_compatible_with_ring_hom eval_alg_hom alg_hom_def, b_prime_decomposition] at h
  rw [map_pow, ← mul_pow]
  simp only [wt, ← iterate_commutes_with_alg_hom_homogeneous_iteration_valuation]
  exact h
theorem polynomial_bound_implies_main {B κ τ : Type} [Fintype B] [Fintype κ] [Fintype τ] {j : B → σ.Q} {u : B → κ → σ.Q} (fb : σ.bounded_approximation_def j u 0)
    (v : τ → σ.Q) {g : σ.Q} (g_at_base : g ≠ 0) (A : ℕ) {f c} (hb : canonical_height_and_annihilator_conjectures.growth_param_conditions.bounded_value_group_property σ f c) (key : ∀ O : ValuationSubring σ.Q, Over dual_algebraic_closure_Q O →
      ∃ β, (∀ i, O.valuation (u β i) = 1) ∧ O.valuation g * value_group_of_family O v ^ A ≤ O.valuation (j β) ^ A * f O) : A * σ.norm_tuple v ≤ c := by
  rcases eq_or_ne v 0 with rfl | v0
  · exact ((congrArg _ (σ.constant_zero_ultraproduct_valuation_measure 0)).trans (mul_zero _)).trans_le zero_le
  obtain ⟨_, _, v', v1, v2, -⟩ := σ.exists_power_family v A
  obtain ⟨_, _, t, -, t1, t2⟩ := hb
  simp only [← v1, ← t1] at key
  have m1 := σ.main_inequality_mass t (v2 v0) fb A 0 1 g_at_base ∅ ∅ (fun O h => (key O h).imp fun _ h => by rw [pow_one]; exact h.2)
    (fun q _ => (key _ (σ.valuation_subring_over_base_ultraproduct_valuation_measure q)).imp fun _ h => ⟨h.1, by rw [pow_one]; exact h.2⟩) fun _ h => h.elim
  have rho_inv_mul_eq_one := σ.valuation_bound_by_minpoly_degree v v' v0 A 1 one_ne_zero fun O _ => by rw [map_one, one_mul, pow_one, v1]
  simp only [σ.outer_measure_empty_ultraproduct_valuation_measure, mul_zero, add_zero, Nat.cast_one, one_mul] at m1 rho_inv_mul_eq_one
  exact rho_inv_mul_eq_one.trans (m1.trans t2)
theorem parametric_inequality_bound_diophantine_height_inequalities {A m c w W : ℕ} {x β₁ β₂ H : ℝ≥0∞} (e_two_arg_function : 0 < A) (h1 : m ≤ A) (h2 : w ≤ W)
    (h : A * x ≤ (c * A : ℕ) * β₁ + m * (w * H) + A * β₂) : x ≤ c * β₁ + W * H + β₂ := by
  refine (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.2 e_two_arg_function.ne') (natCast_ne_top _)).1 (h.trans ?_)
  rw [mul_add, mul_add, Nat.cast_mul, mul_comm (c : ℝ≥0∞) A, mul_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul' (Nat.cast_le.2 h1) (mul_le_mul' (Nat.cast_le.2 h2) le_rfl))) le_rfl
omit [CharZero Ω] in
theorem matrix_vector_product_commutes_with_embedding_homogeneous_iteration_valuation {L Q : Type} [Field L] [Field Q] [Algebra Ω L] [Algebra Ω Q] (e : L →ₐ[Ω] Q) {M m r : ℕ} (P : Fin r → tangent_space_structure M Ω)
    (C : Matrix (Fin m → Fin r) (Fin m → Fin r) Ω) (z : Fin m → Fin (M + 1) → L) (T : Subfield Q)
    (h1 : ∀ a, algebraMap Ω Q a ∈ T) (h2 : ∀ i j, e (z i j) ∈ T) :
    (C.map (algebraMap Ω Q) *ᵥ to_function P fun i => e ∘ z i) = e ∘ (C.map (algebraMap Ω L) *ᵥ to_function P z) ∧
      (∀ J, (C.map (algebraMap Ω L) *ᵥ to_function P z) J ∈ adjoin Ω (Set.range z.uncurry)) ∧
      ∀ a ∈ adjoin Ω (Set.range z.uncurry), e a ∈ T := by
  refine ⟨_root_.funext fun J => ?_, fun J => sum_mem fun K _ => mul_mem (IntermediateField.algebraMap_mem _ _)
    (prod_mem fun i _ => aeval_in_over_ring _ (z := z i) (fun j => subset_adjoin Ω (Set.range z.uncurry) ⟨(i, j), rfl⟩) _), fun a h => adjoin_valuation_bound (T.comap e.toRingHom)
      (fun c => by simpa using h1 c) (by rintro _ ⟨⟨i, j⟩, rfl⟩; exact h2 i j) h⟩
  simp only [Function.comp_apply, mulVec, dotProduct, to_function, map_sum, map_mul, map_prod, aeval_hom_factorization, Matrix.map_apply,
    AlgHom.commutes]
theorem existence_of_frame_galois_lattice_torsion (Φ : smooth_nonvanishing_theta_structure ℚ Ω) {ι : Type} [Fintype ι] (y₀ : ι → Ω) (h₀ : σ.norm_tuple (algebraMap Ω σ.Q ∘ y₀) ≠ 0) :
    ∃ a : Ω, ¬ IsAlgebraic ℚ a := not_forall.1 fun h => h₀ (rational_valued_seq_has_zero_limit fun p =>
  (IntermediateField.mem_bot.1 (Φ.reg (y₀ p) (h _))).imp fun q e =>
    (congrArg (algebraMap Ω σ.Q) e).symm.trans (map_ratCast (algebraMap Ω σ.Q) q))

theorem index_type_constructor (integrated_slice_measure : lam_phi_x_submodule) (loc : hypothesis_b_height_bound_dynamical_systems) (matrix_determinant_bound_corollary : main_theorem_transcendence_bounded_freeness_2) (Φ : smooth_nonvanishing_theta_structure ℚ Ω) (T : Subfield σ.Q) (hT : ∀ a ∈ T, poly_roots_set a ∧ σ.norm_tuple ![1, a] ≠ ⊤)
    (sym_implies : ∀ a, algebraMap Ω σ.Q a ∈ T) {ι : Type} [Fintype ι] (y₀ : ι → Ω) (h₀ : σ.norm_tuple (algebraMap Ω σ.Q ∘ y₀) ≠ 0)
    {H : ℝ≥0∞} (hH : H ≠ ⊤) :
    ∃ (A : auxiliary_data_transcendence_bounded_freeness Φ.I) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
      C.det ≠ 0 ∧ ∀ x : Fin m → Fin (Φ.M + 1) → σ.Q, (∀ i j, x i j ∈ T) →
        (∀ i ν, (primrec_fst_of_tuple Φ.F)^[ν] (x i) ≠ 0 ∧ σ.norm_tuple ((primrec_fst_of_tuple Φ.F)^[ν] (x i)) ≤ H) → period_lift_condition Φ.I Φ.κ x → σ.norm_tuple (C *ᵥ to_function (A.P a) x) ≤ C₀ := by
  obtain ⟨A, l, c, b, w, hA⟩ := matrix_determinant_bound_corollary Ω Φ
  obtain ⟨a₀, h₀⟩ := existence_of_frame_galois_lattice_torsion Φ y₀ h₀
  have k : ∀ {l : ℕ} (b : Fin l → Ω), ∃ β ≠ ⊤, canonical_height_and_annihilator_conjectures.growth_param_conditions.bounded_value_group_property σ (fun O => max 1 (value_group_of_family O (algebraMap Ω σ.Q ∘ b))) β := fun b =>
    ⟨_, σ.option_measure_finite (algebraMap Ω σ.Q ∘ b) fun j => (hT _ (sym_implies (b j))).2, max_one_valuation_realizable _⟩
  obtain ⟨β₁, f1, nat_index_eq⟩ := k b
  obtain ⟨β₂, f2, pair_two_eq_add⟩ := k (Fin.append Φ.b b)
  refine ⟨A, c * β₁ + (∑ a, w a : ℕ) * H + β₂, add_ne_top.2 ⟨add_ne_top.2 ⟨mul_ne_top (natCast_ne_top _) f1,
    mul_ne_top (natCast_ne_top _) hH⟩, f2⟩, fun a m => ?_⟩
  obtain ⟨C, hC, hN⟩ := hA a m m
  clear hA
  refine ⟨C.map (algebraMap Ω σ.Q), by rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det, map_ne_zero], fun x hx hg hi => ?_⟩
  have pair_three_eq_mul : ∀ i, canonical_height_and_annihilator_conjectures.growth_param_conditions.bounded_value_group_property σ (value_group_of_family · ((primrec_fst_of_tuple Φ.F)^[m] (x i))) H := fun i =>
    ⟨_, inferInstance, _, (hg i m).1, fun _ => rfl, (hg i m).2⟩
  have pair_four_eq_neg := ((nat_index_eq.pow (c * Φ.δ ^ m)).mul (canonical_height_and_annihilator_conjectures.growth_param_conditions.bounded_value_group_property.prod_2 fun i => (pair_three_eq_mul i).pow (w a))).mul (pair_two_eq_add.pow (Φ.δ ^ m))
  obtain ⟨L, _, _, _, e, z', hz, alg⟩ := exists_algebraic_lift_to_alg_closed (K := Ω) x.uncurry
  obtain ⟨z, rfl⟩ : ∃ z : Fin m → Fin (Φ.M + 1) → L, z' = z.uncurry := ⟨Function.curry z', rfl⟩
  obtain rfl : x = fun i => e ∘ z i := funext₂ fun i j => (hz (i, j)).symm
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap Ω L).injective
  obtain ⟨n, D, y, main_result_3_2, hy⟩ := existence_of_derivations_for_transcendental Φ h₀ _ alg
  replace hi := alg_indep_from_vanishing e hi
  obtain ⟨η, h_eta_ne_one, eta_pos, hη⟩ := hN L n D y z main_result_3_2 hi hy
  clear hN
  obtain ⟨ev, modular_function_lifted_from_index, eT⟩ := matrix_vector_product_commutes_with_embedding_homogeneous_iteration_valuation e (A.P a) C z T sym_implies hx
  rw [ev]
  generalize C.map (algebraMap Ω L) *ᵥ to_function (A.P a) z = v at hη modular_function_lifted_from_index
  obtain ⟨U, hU, hO⟩ := main_valuation_bound_theorem_homogeneous_iteration_valuation loc Φ b c (w a) m (z := z) main_result_3_2 _ hy
    (fun i j => subset_adjoin Ω (Set.range z.uncurry) ⟨(i, j), rfl⟩) (fun i => (hi.1 i).1)
    (fun i ν h => (hg i ν).1 ((iterate_commutes_with_alg_hom_homogeneous_iteration_valuation e Φ.F ν (z i)).symm.trans (by rw [h]; exact _root_.funext fun _ => map_zero e)))
    (η • v) (fun J => mul_mem h_eta_ne_one (modular_function_lifted_from_index J)) hη
  have fb := integrated_slice_measure σ T hT L e.toRingHom _ D y U main_result_3_2 (fun i => eT _ (hy i)) fun u hu => ⟨(hU u hu).1, fun i => eT _ ((hU u hu).2 i)⟩
  refine parametric_inequality_bound_diophantine_height_inequalities (pow_pos (two_pos.trans_le Φ.two) m) ((Fintype.card_fin m).trans_le (Nat.lt_pow_self Φ.two).le)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    (polynomial_bound_implies_main fb _ (pow_ne_zero (Φ.δ ^ m) ((map_ne_zero e).2 eta_pos)) _ pair_four_eq_neg fun O h => ?_)
  obtain ⟨u, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := hO (O.comap e.toRingHom) fun q =>
    ValuationSubring.mem_comap.2 (by rw [map_ratCast]; exact s_ratio_in_E h q)
  obtain ⟨p1, p2⟩ := push Φ e b _ c (w a) m _ z η _ v O rfl witt_vector_generator_root_height_bounds_3_2
  exact ⟨⟨u, u1⟩, fun i => p1 _ (primrec_snd_unpair i), p2⟩

section
variable {k Q ι : Type} [Field k] [Field Q] [Algebra k Q] {M : ℕ}
theorem reduction_map_lift_addMonoidHom [IsAlgClosed Q] (E : IntermediateField k Q) {I : Ideal (tangent_space_structure M Q)} {F : Fin (M + 1) → tangent_space_structure M Q} (rel_iff_char_equiv : is_eigenform_under_fixing_subgroup E I F)
    (pr : I.IsPrime) (hom : Hom I) {δ t : ℕ} (map_field_element : ∀ j, (F j).IsHomogeneous δ) (maps : ∀ P ∈ I, bind₁ F P ∈ I)
    (G : Fin (M + 1) → Fin (M + 1) → tangent_space_structure M Q) (hG : ∀ i, X i ^ (t + δ) - ∑ j, G i j * F j ∈ I ∧
      ∀ j, (G i j).IsHomogeneous t ∧ ∀ α, (G i j).coeff α ∈ E) {J : Ideal (tangent_space_structure M E)}
    (left_kernel_of_one_minus_eps : J = I.comap (MvPolynomial.map (algebraMap E Q))) : ∃ (F' : Fin (M + 1) → tangent_space_structure M E) (G' : Fin (M + 1) → Fin (M + 1) → tangent_space_structure M E),
      Hom J ∧ (∀ (L : Type) [Field L] [Algebra E L], (J.map (MvPolynomial.map (algebraMap E L))).IsPrime) ∧
      Algebra.trdeg E (tangent_space_structure M E ⧸ J) = Algebra.trdeg Q (tangent_space_structure M Q ⧸ I) ∧ (∀ j, (F' j).IsHomogeneous δ) ∧ (∀ P ∈ J, bind₁ F' P ∈ J) ∧
      primrec_fst_of_tuple (L := Q) F' = primrec_fst_of_tuple F ∧ (∀ i j, (G' i j).IsHomogeneous t) ∧ ∀ i, X i ^ (t + δ) - ∑ j, G' i j * F' j ∈ J := by
  choose F' hF using fun j => gen_sub_iterate (K := E) (F j) fun α => ⟨⟨_, rel_iff_char_equiv.1 j α⟩, rfl⟩
  choose G' hG' using fun i j => gen_sub_iterate (K := E) (G i j) fun α => ⟨⟨_, ((hG i).2 j).2 α⟩, rfl⟩
  have hh : ∀ {P : tangent_space_structure M E} {P' m}, MvPolynomial.map (algebraMap E Q) P = P' → P'.IsHomogeneous m → P.IsHomogeneous m :=
    fun e h => IsHomogeneous.of_map (algebraMap E Q).injective (by rw [e]; exact h)
  have d2 : J.map (MvPolynomial.map (algebraMap E Q)) = I := by rw [left_kernel_of_one_minus_eps]; exact rel_iff_char_equiv.2
  have h_aux_4 : ∀ P, P ∈ J ↔ MvPolynomial.map (algebraMap E Q) P ∈ I := fun P => by rw [left_kernel_of_one_minus_eps, Ideal.mem_comap]
  have p2 : (J.map (MvPolynomial.map (algebraMap E Q))).IsPrime := by rw [d2]; exact pr
  refine ⟨F', G', fun P hP m => ?_, fun L _ _ => holds_commutation_under_algebra_map J p2, (trdeg_quotient_preserved J p2).trans (by rw [d2]), fun j => hh (hF j) (map_field_element j),
    fun P hP => ?_, funext₂ fun x j => ?_, fun i j => hh (hG' i j) ((hG i).2 j).1, fun i => ?_⟩
  · have e : MvPolynomial.map (algebraMap E Q) (homogeneousComponent m P) =
        homogeneousComponent m (MvPolynomial.map (algebraMap E Q) P) := MvPolynomial.ext _ _ fun α => by
      simp only [coeff_map, coeff_homogeneousComponent]; split_ifs <;> simp
    rw [h_aux_4, e]; exact hom _ ((h_aux_4 P).1 hP) m
  · rw [h_aux_4, map_bind₁, _root_.funext hF]; exact maps _ ((h_aux_4 P).1 hP)
  · change aeval x (F' j) = aeval x (F j)
    rw [← hF, aeval_map_algebraMap]
  · simpa only [h_aux_4, map_sub, map_pow, map_X, map_sum, map_mul, hF, hG'] using (hG i).1
theorem coeff_invert_map [Algebra ℚ Q] (y : ι → Q) (T : Subfield Q) (h : ∀ i, y i ∈ T) : ∃ y' : ι → adjoin ℚ (Set.range y),
    algebraMap _ Q ∘ y' = y ∧ (∀ a, a ∈ Subfield.closure (Set.range y')) ∧ ∀ a : adjoin ℚ (Set.range y), algebraMap _ Q a ∈ T := by
  let y' : ι → adjoin ℚ (Set.range y) := fun p => ⟨y p, subset_adjoin _ _ ⟨p, rfl⟩⟩
  refine ⟨y', rfl, fun a => ?_, fun a => adjoin_valuation_bound T (fun q => by simp) (Set.forall_mem_range.2 h) a.2⟩
  obtain ⟨a', h1, h2⟩ := adjoin_valuation_bound (Ω := ℚ) (s := Set.range y) (a := a.1) ((Subfield.closure (Set.range y')).map (algebraMap _ Q))
    (fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q)
    (by rintro _ ⟨p, rfl⟩; exact ⟨y' p, Subfield.subset_closure ⟨p, rfl⟩, rfl⟩) a.2
  rwa [← show a' = a from Subtype.ext h2]
end
theorem small_truncation_span (D : enriched_data σ) (hom : ∀ j, (D.F j).IsHomogeneous D.δ) {H : ℝ≥0∞}
    (hb : ∀ x : Fin (D.M + 1) → σ.Q, x ∈ D.P → σ.norm_tuple x ≤ H) (ν : ℕ) {x : Fin (D.M + 1) → σ.Q} (hx : x ∈ D.P) :
    (primrec_fst_of_tuple D.F)^[ν] x ≠ 0 ∧ σ.norm_tuple ((primrec_fst_of_tuple D.F)^[ν] x) ≤ H := by
  obtain ⟨c, hc⟩ : ∃ c : σ.Q, c • (primrec_fst_of_tuple D.F)^[ν] x ∈ D.P := by
    induction ν with
    | zero => exact ⟨1, by rw [one_smul]; exact hx⟩
    | succ ν ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨c', h⟩ := D.stab_u _ hc
      rw [lin_map_smul hom, smul_smul, ← Function.iterate_succ_apply' (primrec_fst_of_tuple D.F)] at h
      exact ⟨_, h⟩
  exact ⟨right_ne_zero_of_smul hc.1, (σ.conjugation_element_smul_zeta _ (left_ne_zero_of_smul hc.1)).ge.trans (hb _ hc)⟩

theorem chain_to_matrix_bound_holds_height_bounds : chain_to_matrix_bound := by
  intro main_result_5_2 hb integrated_slice_measure loc matrix_determinant_bound_corollary σ D
  obtain ⟨T, hT⟩ := taylor_map_existence σ
  obtain ⟨H, hH, hb⟩ := hb σ D
  obtain ⟨-, hom, cert⟩ := main_result_5_2 σ D.toexterior_clifford_module_structure
  obtain ⟨t, G, hG⟩ := cert _ D.rel_iff_char_equiv
  obtain ⟨F, G', d1, d2, d3, two_le_W3_two_pow_2, complex_sum_le, ap, derivation_six_is_zero, h_derivation_bound_2⟩ := reduction_map_lift_addMonoidHom D.E D.rel_iff_char_equiv D.prime D.hom hom D.maps G hG (J := D.J) rfl
  have real_part : ∀ x ∈ D.P, ∀ i, x i = 1 → ∀ j, x j ∈ T := fun x hx i hi j =>
    (hT _).2 ⟨hx.2.2.1 j, ne_top_of_le_ne_top hH ((valuation_le_extended_tuple hi j).trans (hb x hx))⟩
  obtain ⟨y, parameter_y_at_least_one, y2, main_inductive_statement_measure_on_varieties⟩ := coeff_invert_map D.y.uncurry T fun p => real_part _ (D.mem p.1).1 0 (D.mem p.1).2 p.2
  obtain ⟨s, b, top, map_aeval_2⟩ := existence_good_basis_for_valuation (two_pos.trans_le D.two).ne' D.J F G' two_le_W3_two_pow_2 derivation_six_is_zero h_derivation_bound_2 y y2
  obtain ⟨A, C₀, h0, h⟩ := index_type_constructor integrated_slice_measure loc matrix_determinant_bound_corollary
    { s := s, M := D.M, κ := D.κ, δ := D.δ, b := b, top := top, reg := fun a => algebraic_elements_are_base a ((hT _).1 (main_inductive_statement_measure_on_varieties a)).1, two := D.two
      pos := D.pos, I := D.J, hom := d1, holds_commutation_under_algebra_map := d2, dim := d3.trans D.dim, F := F, map_field_element := two_le_W3_two_pow_2, maps := complex_sum_le
      map_aeval_2 := fun L _ _ O x _ => map_aeval_2 L O x } T (fun a => (hT a).1) main_inductive_statement_measure_on_varieties y (by rw [parameter_y_at_least_one, D.one]; exact one_ne_zero) hH
  refine ⟨A, C₀, h0, fun a m => ?_⟩
  obtain ⟨C, h1, h2⟩ := h a m
  refine ⟨C, h1, fun x hx hi => h2 x (fun i => (hi.1 i).2.elim (real_part _ (hx i))) (fun i ν => ?_) hi⟩
  dsimp only
  rw [ap]
  exact small_truncation_span D.toenriched_data hom hb ν (hx i)

end
end transcendence_bounded_freeness.matrix_bound_from_data
