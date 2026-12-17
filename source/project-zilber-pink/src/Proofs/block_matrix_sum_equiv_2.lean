import Proofs.analytic_equiv_bounds
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds.number_theoretic_transfer
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev matrix_update_algebra_hom (j : Bool) : topologically_generates g → topologically_generates (g + g) := Sum.map (pair_shift j) (pair_shift j)
theorem fin_sum_equiv_inl_inr (j : Bool) (a : Fin g) : finSumFinEquiv.symm (pair_shift j a) = cond j (.inr a) (.inl a) := Equiv.symm_apply_apply _ _
theorem e2_sum_inl_inr (j : Bool) (p : topologically_generates g) : e2 g (matrix_update_algebra_hom j p) = cond j (.inr p) (.inl p) := by
  cases j <;> cases p <;> simp [e2, fin_sum_equiv_inl_inr]
theorem bool_inj_injective {i j : Bool} {a b : Fin g} : pair_shift i a = pair_shift j b ↔ i = j ∧ a = b := by
  rw [pair_shift, pair_shift, Equiv.apply_eq_iff_eq]; cases i <;> cases j <;> simp
theorem sum_double_surjective (x : topologically_generates (g + g)) : ∃ j p, x = matrix_update_algebra_hom j p := by
  rcases h : e2 g x with p | p
  exacts [⟨false, p, (e2 g).injective (h.trans (e2_sum_inl_inr false p).symm)⟩, ⟨true, p, (e2 g).injective (h.trans (e2_sum_inl_inr true p).symm)⟩]
section
variable {R : Type} [CommRing R]
theorem from_blocks_apply (a : Bool → matrix_over g R) (i j : Bool) (p q : topologically_generates g) : block_matrix_from_bool a (matrix_update_algebra_hom i p) (matrix_update_algebra_hom j q) = if i = j then a j p q else 0 := by
  rw [block_matrix_from_bool, submatrix_apply, e2_sum_inl_inr, e2_sum_inl_inr]; cases i <;> cases j <;> simp
theorem from_blocks_ext {A B : matrix_over (g + g) R} (h : ∀ i j p q, A (matrix_update_algebra_hom i p) (matrix_update_algebra_hom j q) = B (matrix_update_algebra_hom i p) (matrix_update_algebra_hom j q)) : A = B := by
  ext x y
  obtain ⟨i, p, rfl⟩ := sum_double_surjective x
  obtain ⟨j, q, rfl⟩ := sum_double_surjective y
  exact h i j p q
def from_blocks_alg_hom (g : ℕ) (R : Type) [CommRing R] : (Bool → matrix_over g R) →ₐ[R] matrix_over (g + g) R := .ofLinearMap
  { toFun := block_matrix_from_bool
    map_add' := fun a b => from_blocks_ext fun i j p q => by simp only [Matrix.add_apply, from_blocks_apply]; split_ifs <;> simp
    map_smul' := fun c a => from_blocks_ext fun i j p q => by simp only [Matrix.smul_apply, from_blocks_apply]; split_ifs <;> simp }
  (by simp [block_matrix_from_bool]) fun a b => by simp [block_matrix_from_bool, fromBlocks_multiply]
theorem from_blocks_transpose (a : Bool → matrix_over g R) : (block_matrix_from_bool a)ᵀ = block_matrix_from_bool fun j => (a j)ᵀ := by simp [block_matrix_from_bool, fromBlocks_transpose]
theorem from_blocks_ones : block_matrix_from_bool (fun _ => J (Fin g) R) = J (Fin (g + g)) R := from_blocks_ext fun i j p q => by
  rw [from_blocks_apply]; cases p <;> cases q <;> by_cases h : i = j <;> simp [J, Matrix.one_apply, bool_inj_injective, h]
theorem from_blocks_map {R' : Type} [CommRing R'] (f : R → R') (h : f 0 = 0) (a : Bool → matrix_over g R) :
    (block_matrix_from_bool a).map f = block_matrix_from_bool fun j => (a j).map f := from_blocks_ext fun i j p q => by
  simp only [Matrix.map_apply, from_blocks_apply]; split_ifs <;> simp [h]
theorem from_blocks_mul (a b : Bool → matrix_over g R) : block_matrix_from_bool a * block_matrix_from_bool b = block_matrix_from_bool fun j => a j * b j := ((from_blocks_alg_hom g R).map_mul a b).symm
end
def symplectic_from_blocks_hom (g : ℕ) : (Bool → multiplicative_submultiplicative g) →* multiplicative_submultiplicative (g + g) where
  toFun γ := ⟨block_matrix_from_bool fun j => (γ j).1, SymplecticGroup.mem_iff.2 (by
    rw [← from_blocks_ones, from_blocks_transpose, from_blocks_mul, from_blocks_mul]; exact congrArg block_matrix_from_bool (funext fun j => SymplecticGroup.mem_iff.1 (γ j).2))⟩
  map_one' := Subtype.ext (from_blocks_alg_hom g ℤ).map_one
  map_mul' γ δ := Subtype.ext (from_blocks_mul (fun j => (γ j).1) fun j => (δ j).1).symm

theorem symplectic_group_double_covering_embedding : group_double_covering_embedding := fun g => ⟨fun R _ => ⟨from_blocks_alg_hom g R, fun _ => rfl, from_blocks_transpose, from_blocks_ones, from_blocks_apply⟩, sum_double_surjective, symplectic_from_blocks_hom g, fun _ => rfl⟩

def antisym_to_sym_linear (g : ℕ) : upper_triangle_function g →ₗ[ℂ] triplet_structure g where
  toFun := sym
  map_add' v w := by ext i j; simp only [sym, of_apply, Matrix.add_apply]; split_ifs <;> rfl
  map_smul' c w := by ext i j; simp only [sym, of_apply, Matrix.smul_apply]; split_ifs <;> rfl
theorem sym_is_symm_inv {τ : triplet_structure g} (h : τ.IsSymm) : sym (restrict_upper τ) = τ := by
  ext i j; simp only [sym, of_apply, restrict_upper]; split_ifs; exacts [rfl, h.apply i j]
theorem block_diag_posDef_of_posDef {A B : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef) (hB : B.PosDef) : (fromBlocks A 0 0 B).PosDef := by
  refine .of_dotProduct_mulVec_pos (hA.1.fromBlocks (by simp) hB.1) fun x hx => ?_
  have a := hA.posSemidef.dotProduct_mulVec_nonneg (x ∘ .inl)
  have b := hB.posSemidef.dotProduct_mulVec_nonneg (x ∘ .inr)
  rw [star_trivial, fromBlocks_mulVec, dotProduct_block, zero_mulVec, zero_mulVec, add_zero, zero_add]
  by_cases h : x ∘ .inl = 0
  · exact add_pos_of_nonneg_of_pos a (hB.dotProduct_mulVec_pos fun h' => hx (funext (Sum.rec (congrFun h) (congrFun h'))))
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h) b

theorem pairing_axiom_from_symplectic_hypotheses : pairing_from_hypotheses := by
  intro l1 delta_eq_difference h_main_implication _ g
  have witt_trunc_lift := fun {g} v => ((delta_eq_difference g).2.1 v).2
  have sd : ∀ v : Bool → upper_triangle_function g, sym (symmetric_block_matrix v) = _ := fun v => sym_is_symm_inv (((witt_trunc_lift _).fromBlocks (by simp) (witt_trunc_lift _)).submatrix _)
  have hs : ∀ v : Bool → upper_triangle_function g, (∀ j, v j ∈ transcendence_flatness_framework g) → symmetric_block_matrix v ∈ transcendence_flatness_framework (g + g) := fun v h => ⟨witt_trunc_lift _, by
    have := (block_diag_posDef_of_posDef (h false).2 (h true).2).submatrix finSumFinEquiv.symm.injective
    rw [sd, ← submatrix_map, fromBlocks_map]
    simpa using this⟩
  have integrated_counting_function : ∀ v : Bool → upper_triangle_function g, (∀ j, v j ∈ transcendence_flatness_framework g) → upper_to_real_block (symmetric_block_matrix v) = block_matrix_from_bool fun j => upper_to_real_block (v j) := fun v h => by
    refine ((((l1 _).1 _ (hs v h)).2.2.2.2 _).1 ?_).symm
    have c := fun j => (((l1 _).1 _ (h j)).2.2.2.2 (upper_to_real_block (v j))).2 rfl
    unfold is_eigenvalue_condition at c
    have e : fromRows (sym (symmetric_block_matrix v)) (1 : triplet_structure (g + g)) = (fromBlocks (fromRows (sym (v false)) (1 : triplet_structure g)) 0 0
        (fromRows (sym (v true)) (1 : triplet_structure g))).submatrix (e2 g) finSumFinEquiv.symm := by
      ext x y
      obtain ⟨i, p, rfl⟩ := sum_double_surjective x
      rw [submatrix_apply, e2_sum_inl_inr, sd, ← submatrix_one_equiv finSumFinEquiv.symm, ← fromBlocks_one]
      cases i <;> cases p <;> simp only [Sum.map_inl, Sum.map_inr, fromRows_apply_inl, fromRows_apply_inr, submatrix_apply,
        fin_sum_equiv_inl_inr] <;> rcases finSumFinEquiv.symm y with _ | _ <;> rfl
    rw [is_eigenvalue_condition, e, from_blocks_map _ ofReal_zero, block_matrix_from_bool, submatrix_mul_equiv, fromBlocks_multiply, c, c]
    ext x y
    simp only [submatrix_apply, Matrix.smul_apply]
    rcases e2 g x with _ | _ <;> rcases finSumFinEquiv.symm y with _ | _ <;> simp
  refine ⟨fun j => ⟨LinearMap.toContinuousLinearMap
      { toFun := extract_bool_block j
        map_add' := fun v w => congrArg (fun τ : triplet_structure (g + g) => restrict_upper (τ.submatrix (pair_shift j) (pair_shift j))) ((antisym_to_sym_linear _).map_add v w)
        map_smul' := fun v w => congrArg (fun τ : triplet_structure (g + g) => restrict_upper (τ.submatrix (pair_shift j) (pair_shift j))) ((antisym_to_sym_linear _).map_smul v w) },
      fun _ => rfl⟩, ⟨LinearMap.toContinuousLinearMap
      { toFun := symmetric_block_matrix
        map_add' := fun v w => funext fun p => ?_
        map_smul' := fun v w => funext fun p => ?_ }, fun _ => rfl⟩, fun j v h => ⟨witt_trunc_lift _, ?_⟩,
    fun v => ⟨fun j => ?_, fun h => ⟨hs v h, integrated_counting_function v h, fun γ δ e => ?_, fun κ v' h' e j x => ?_⟩⟩⟩
  · have a : ∀ a b : upper_triangle_function g, sym (a + b) = sym a + sym b := (antisym_to_sym_linear g).map_add
    simp only [symmetric_block_matrix, restrict_upper, submatrix_apply, Pi.add_apply, a]
    rcases finSumFinEquiv.symm p.1.1 with _ | _ <;> rcases finSumFinEquiv.symm p.1.2 with _ | _ <;> simp
  · have a : ∀ b : upper_triangle_function g, sym (v • b) = v • sym b := (antisym_to_sym_linear g).map_smul v
    simp only [symmetric_block_matrix, restrict_upper, submatrix_apply, Pi.smul_apply, a]
    rcases finSumFinEquiv.symm p.1.1 with _ | _ <;> rcases finSumFinEquiv.symm p.1.2 with _ | _ <;> simp
  · rw [extract_bool_block, sym_is_symm_inv ((witt_trunc_lift v).submatrix _)]
    exact h.2.submatrix fun a b e => (bool_inj_injective.1 e).2
  · rw [extract_bool_block, sd, ← ((delta_eq_difference g).2.1 (v j)).1]
    congr 1; ext a b; cases j <;> simp [fin_sum_equiv_inl_inr]
  · obtain rfl : γ = symplectic_from_blocks_hom g δ := Subtype.ext e
    have a := fun j => ((delta_eq_difference g).2.2.2 (δ j) _ (h j)).2.1
    have s : ∀ δ, coord_is_special ℝ (symplectic_from_blocks_hom g δ) = block_matrix_from_bool fun j => coord_is_special ℝ (δ j) := fun δ => from_blocks_map Int.cast Int.cast_zero fun j => (δ j).1
    rw [← ((delta_eq_difference _).2.1 (extend_action _ _)).1, (l1 _).2.1 ((delta_eq_difference _).2.2.2 _ _ (hs v h)).2.1 (hs _ a) ?_, ((delta_eq_difference _).2.1 _).1]
    refine (((h_main_implication _).2.2 _).2 _ (hs v h)).trans (Eq.trans ?_ (integrated_counting_function _ a).symm)
    rw [conjugate_by_gamma_group_action_analytic_solution, ← map_inv, s, s, integrated_counting_function v h, from_blocks_mul, from_blocks_mul]
    exact congrArg block_matrix_from_bool (funext fun j => (((h_main_implication _).2.2 _).2 _ (h j)).symm)
  · have q : ∀ v : Bool → upper_triangle_function g, (∀ j, v j ∈ transcendence_flatness_framework g) → ∀ x y, (Sum.elim x y ∘ e2 g) ⬝ᵥ neg_j_times_tau (sym (symmetric_block_matrix v)) *ᵥ (Sum.elim x y ∘ e2 g) =
        x ⬝ᵥ neg_j_times_tau (sym (v false)) *ᵥ x + y ⬝ᵥ neg_j_times_tau (sym (v true)) *ᵥ y := fun v h x y => by
      rw [show neg_j_times_tau (sym (symmetric_block_matrix v)) = block_matrix_from_bool fun j => neg_j_times_tau (sym (v j)) from (congrArg₂ (fun a b => -(a * b)) from_blocks_ones.symm (integrated_counting_function v h)).trans
        ((congrArg _ (from_blocks_mul _ _)).trans (map_neg (from_blocks_alg_hom g ℝ) fun j => J (Fin g) ℝ * upper_to_real_block (v j)).symm), block_matrix_from_bool, submatrix_mulVec_equiv,
        comp_equiv_dotProduct_comp_equiv]
      simp [Function.comp_assoc, fromBlocks_mulVec]
    cases j
    · simpa [q v h, q v' h'] using e (Sum.elim x 0 ∘ e2 g)
    · simpa [q v h, q v' h'] using e (Sum.elim 0 x ∘ e2 g)

theorem pair_implication_valuation_approximation : subgroup_lift_implication := by
  intro delta_eq_difference _ fourier_transform_sum_b_identity g d e _ _ h S Γ H U
  obtain ⟨bound_iterated, ⟨ι, hι⟩, -, b⟩ := fourier_transform_sum_b_identity g
  choose π hπ using bound_iterated
  have inj : Function.Injective (symplectic_from_blocks_hom g) := fun γ δ e => funext fun j => Subtype.ext (Matrix.ext fun p q => by
    simpa [symplectic_from_blocks_hom, from_blocks_apply] using congrArg (fun a : multiplicative_submultiplicative (g + g) => a.1 (matrix_update_algebra_hom j p) (matrix_update_algebra_hom j q)) e)
  let E := (Subgroup.pi Set.univ Γ).equivMapOfInjective (symplectic_from_blocks_hom g) inj
  have boolean_component_weight : ∀ {p : full_point (g + g) d e} {v : Bool → upper_triangle_function g}, (∀ j, (p.1, (v j, p.2.2)) ∈ S j) → ∀ j, v j ∈ transcendence_flatness_framework g :=
    fun a j => (H j).2 _ (a j)
  refine ⟨_, fun j => (Pi.evalMonoidHom _ j).comp ((Subgroup.subtype _).comp E.symm.toMonoidHom),
    ⟨(H false).1.ne, fun p ⟨v, a, c⟩ => ⟨((H false).1.mem _ (c false)).1, fun γ _ => ((delta_eq_difference _).2.2.2 γ _ (a ▸ ((b v).2 (boolean_component_weight c)).1)).1⟩,
      ?_, fun w_is_grade_zero h0 => ?_, fun p ⟨v, a, c⟩ => ?_⟩, fun γ => congrArg (·.1.1) (E.apply_symm_apply γ).symm,
    fun j γ => (E.symm γ).2 j trivial, fun δ a => ⟨E ⟨δ, fun j _ => a j⟩, fun j => congrArg (·.1 j) (E.symm_apply_apply _)⟩⟩
  · rintro _ ⟨δ, a, rfl⟩ p ⟨v, c, c'⟩
    exact ⟨_, (congrArg _ c).trans (((b v).2 (boolean_component_weight c')).2.2.1 _ δ rfl), fun j => (H j).1.u_range_countable _ (a j trivial) _ (c' j)⟩
  · choose r height_zero_real B germ_valuation_axioms etale_lifting general_block_matrix using fun j => (H j).1.loc w_is_grade_zero h0
    have matrix_entry_bound_conjTranspose : ∀ j, ∀ σ ∈ B j, ContinuousAt (fun w => (σ w).2) w_is_grade_zero := fun j σ a =>
      ((etale_lifting j σ a).1 w_is_grade_zero (mem_ball_self (height_zero_real j))).continuousAt.snd
    have reindex_family_via_equiv_structure_transfer_via_reindexing : ∀ᶠ w in 𝓝 w_is_grade_zero, ∀ j, w ∈ ball w_is_grade_zero (r j) := eventually_all.2 fun j => ball_mem_nhds _ (height_zero_real j)
    have fin := Set.Finite.pi' germ_valuation_axioms
    have ev : ∀ᶠ w in 𝓝 w_is_grade_zero, ∀ σ ∈ {σ : Bool → _ | ∀ j, σ j ∈ B j}, ∀ j,
        ((σ j w).2 = (σ false w).2 ↔ (σ j w_is_grade_zero).2 = (σ false w_is_grade_zero).2) :=
      (eventually_all_finite fin).2 fun σ a => eventually_all.2 fun j => by
        by_cases c : (σ j w_is_grade_zero).2 = (σ false w_is_grade_zero).2
        · obtain ⟨W, w_of_EE_identity, w_of_WEx_identity⟩ := U (w_is_grade_zero, (σ false w_is_grade_zero).2) h0
          filter_upwards [reindex_family_via_equiv_structure_transfer_via_reindexing, (continuousAt_id.prodMk (matrix_entry_bound_conjTranspose _ _ (a false))).preimage_mem_nhds w_of_EE_identity,
            (continuousAt_id.prodMk (matrix_entry_bound_conjTranspose _ _ (a j))).preimage_mem_nhds (c ▸ w_of_EE_identity)] with w x y z
          exact iff_of_true (Prod.ext_iff.1 (w_of_WEx_identity ⟨z, j, _, (etale_lifting j _ (a j)).2 w (x j)⟩
            ⟨y, false, _, (etale_lifting _ _ (a false)).2 w (x false)⟩ rfl)).2 c
        · exact (((matrix_entry_bound_conjTranspose _ _ (a j)).ne_iff_eventually_ne (matrix_entry_bound_conjTranspose _ _ (a false))).1 c).mono fun w x => iff_of_false x c
    obtain ⟨s, s0, hs⟩ := Metric.mem_nhds_iff.1 (reindex_family_via_equiv_structure_transfer_via_reindexing.and ev)
    refine ⟨s, s0, _, (fin.inter_of_left {σ | ∀ j, (σ j w_is_grade_zero).2 = (σ false w_is_grade_zero).2}).image
      fun σ w => (ι fun j => (σ j w).1, (σ false w).2), ?_, fun p ⟨v, a, c⟩ x => ?_⟩
    · rintro _ ⟨σ, ⟨a, c⟩, rfl⟩
      have analytic := fun j w x => (etale_lifting j _ (a j)).1 w ((hs x).1 j)
      refine ⟨fun w x => ((ι.analyticAt _).comp (AnalyticAt.pi fun j => analyticAt_fst.comp (analytic j w x))).prod
        (analyticAt_snd.comp (analytic false w x)), fun w x => ⟨_, hι _, fun j => ?_⟩⟩
      have := (etale_lifting j _ (a j)).2 w ((hs x).1 j)
      rwa [← Prod.mk.eta (p := σ j w), ((hs x).2 σ a j).2 (c j)] at this
    · choose δ d1 σ d2 d3 using fun j => general_block_matrix j _ (c j) ((hs x).1 j)
      have u := fun j => congrArg Prod.snd (d3 j)
      refine ⟨symplectic_from_blocks_hom g δ, ⟨δ, fun j _ => d1 j, rfl⟩, _, ⟨σ, ⟨d2, fun j => ((hs x).2 σ d2 j).1 ((u j).symm.trans (u false))⟩, rfl⟩,
        Prod.ext (a.trans ?_) (u false)⟩
      refine Eq.trans (congrArg symmetric_block_matrix (funext fun j => congrArg Prod.fst (d3 j))) (Eq.trans ?_ (congrArg (extend_action _) (hι _).symm))
      exact (((b _).2 fun j => (H j).2 _ ((etale_lifting j _ (d2 j)).2 _ ((hs x).1 j))).2.2.1 _ δ rfl).symm
  · choose W w_of_EE_identity w_of_WEx_identity using fun j => (H j).1.inj _ (c j)
    have predicate_from_base_condition : ∀ {p : full_point (g + g) d e} {v}, p.2.1 = symmetric_block_matrix v → ∀ j, π j p.2.1 = v j := fun {p v} a j => by rw [hπ, a, (b v).1]
    refine ⟨{q | ∀ j, (q.1, (π j q.2.1, q.2.2)) ∈ W j}, eventually_all.2 fun j => ContinuousAt.preimage_mem_nhds
      (f := fun q : full_point (g + g) d e => (q.1, (π j q.2.1, q.2.2))) (by fun_prop) (by rw [predicate_from_base_condition a]; exact w_of_EE_identity j), ?_⟩
    rintro q ⟨⟨x, x1, c0_prime_bound⟩, n0_times_c0_cubed_bound⟩ q' ⟨⟨y, one_le_y_x, y2⟩, h_zero_set_cover⟩ e
    have u := fun j => w_of_WEx_identity j ⟨c0_prime_bound j, predicate_from_base_condition x1 j ▸ n0_times_c0_cubed_bound j⟩ ⟨y2 j, predicate_from_base_condition one_le_y_x j ▸ h_zero_set_cover j⟩ e
    exact Prod.ext e (Prod.ext (x1.trans ((congrArg symmetric_block_matrix (funext fun j => congrArg (·.2.1) (u j))).trans one_le_y_x.symm))
      (congrArg (·.2.2) (u false)))

end matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure
