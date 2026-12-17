module
public import Proofs.filtration_complement_evaluation
public import Proofs.finset_sum_pairing_identities

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}
namespace zeta_measure_structure
variable (S : zeta_measure_structure D)

def row_update_single (γ : ℝ → ℝ≥0) (n : ℕ) (a : Fin n → ℝ≥0) : divisibility_structure W n := fun E =>
  span_of_finset_pairwise Finset.univ fun j : Fin n => a j • S.G γ n (j + 1) E

variable {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {E : saturation_set → ZMod (p ^ n)}

theorem convolution_zero_vector (γ : ℝ → ℝ≥0) (E : saturation_set → ZMod (p ^ n)) : S.row_update_single γ n 0 E = 0 :=
  finset_sum_eq_zero_of_all_zero fun _ _ => normed_smul_metric_space.zero_smul' _

theorem convolution_smul_linearity (γ : ℝ → ℝ≥0) (t : ℝ≥0) (a : Fin n → ℝ≥0) (E : saturation_set → ZMod (p ^ n)) :
    S.row_update_single γ n (t • a) E = t • S.row_update_single γ n a E := by
  rw [row_update_single, row_update_single, scalar_mul_diameter]
  exact finite_sum_congruence_scaled_grid_lattice_3 fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

theorem g_output_in_cone (hγ : polynomial_function_family p γ) {j : ℕ} (hj : j ≤ n) (E : saturation_set → ZMod (p ^ n)) :
    Cone (S.def_dense_subspace_set n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem scaled_generator_in (hγ : polynomial_function_family p γ) (t : ℝ≥0) (j : Fin n) (E : saturation_set → ZMod (p ^ n)) :
    Cone (S.def_dense_subspace_set n E) (t • S.G γ n (j + 1) E) :=
  .smul t (S.g_output_in_cone hγ j.2 E)

theorem W_E_in_cone (E : saturation_set → ZMod (p ^ n)) : Cone (S.def_dense_subspace_set n E) (gamma_condition W E) :=
  .gen (.inr (.inr rfl))

variable [W.IsDense]

theorem cone_of_convolution (hγ : polynomial_function_family p γ) (hE : proper_analytic_action_data E) (a : Fin n → ℝ≥0) :
    Cone (S.def_dense_subspace_set n E) (S.row_update_single γ n a E) :=
  (S.cone_nonempty_and_members_in_E hE).1.finsum_mem_cone fun j _ => S.scaled_generator_in hγ (a j) j E

theorem convolution_additive_weighted_sum_generators (hγ : polynomial_function_family p γ) (hE : proper_analytic_action_data E) (a b : Fin n → ℝ≥0) :
    S.row_update_single γ n (a + b) E = S.row_update_single γ n a E ⊞₂ S.row_update_single γ n b E := by
  have flat := (S.cone_nonempty_and_members_in_E (n := n) hE).1
  have m := fun c j => S.scaled_generator_in hγ c j E
  rw [row_update_single, row_update_single, row_update_single, ← flat.finset_sum_distributes_over_binary_op (fun j _ => m (a j) j) fun j _ => m (b j) j]
  refine finite_sum_congruence_scaled_grid_lattice_3 fun j _ => flat.ext (m _ j) (flat.box _ (m _ j) _ (m _ j)) fun z hz => ?_
  rw [flat.add _ (m _ j) _ (m _ j) z hz, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, Pi.add_apply,
    NNReal.coe_add, add_mul]

theorem convolution_single_coordinate (hγ : polynomial_function_family p γ) (hE : proper_analytic_action_data E) {a : Fin n → ℝ≥0} (j : Fin n)
    (ha : ∀ j' ≠ j, a j' = 0) : S.row_update_single γ n a E = a j • S.G γ n (j + 1) E :=
  (S.cone_nonempty_and_members_in_E hE).1.finprod_single (Finset.mem_univ j) (S.scaled_generator_in hγ _ j E) fun j' _ e => by
    rw [ha j' e, normed_smul_metric_space.zero_smul']

theorem weighted_cone_sum_pairing_formula (hγ : polynomial_function_family p γ) (hγ' : polynomial_function_family p γ') (hE : proper_analytic_action_data E) (a b : Fin n → ℝ≥0) :
    fin_sum_inclusion (S.row_update_single γ n a E) (S.row_update_single γ' n b E) =
      ∑ j : Fin n, ∑ j' : Fin n, (a j : ℝ) * ((min (j : ℕ) j' + 1) * inner_product_module_map_teichmuller p γ γ') * b j' := by
  rw [row_update_single, row_update_single, (S.cone_nonempty_and_members_in_E hE).1.pairing_of_sums_expansion (fun j _ => S.scaled_generator_in hγ (a j) j E)
    fun j _ => S.scaled_generator_in hγ' (b j) j E]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [inner_smul_left_nnreal, inner_smul_right_normed_cone_structure, S.gram γ γ' n _ _ E hγ hγ' j.2 j'.2 hE, Nat.succ_min_succ]
  push_cast
  ring

theorem convolution_support_identity (hγ : polynomial_function_family p γ) (hE : proper_analytic_action_data E) (a : Fin n → ℝ≥0) :
    fin_sum_inclusion (S.row_update_single γ n a E) (gamma_condition W E) = measure_minkowski_constructions.lift_sum_formula n (integral_single p γ) a := by
  rw [hermitian_trace_form_symmetric, row_update_single, (S.cone_nonempty_and_members_in_E hE).1.pairing_finset_sum (S.W_E_in_cone E) fun j _ => S.scaled_generator_in hγ (a j) j E,
    measure_minkowski_constructions.lift_sum_formula]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right_normed_cone_structure, S.inner_product_top_with_g_formula hγ j.2 hE]
  push_cast
  ring

theorem convolution_equivariance_weighted_sum_generators (hγ : polynomial_function_family p γ) (a : Fin n → ℝ≥0) : eqv_and_measurable_structure (S.row_update_single γ n a) where
  eqv g E hE := by
    rw [row_update_single, row_update_single, smul_finite_sum]
    exact finite_sum_congruence_scaled_grid_lattice_3 fun j _ => ((S.G_satisfies_property hγ j.2).eqv.smul (a j)) g E hE
  valid_implies_well_formed E hE := ((S.cone_nonempty_and_members_in_E hE).2 _ (S.cone_of_convolution hγ hE a)).1

theorem convolution_unit_invariance (hγ : polynomial_function_family p γ) (a : Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : proper_analytic_action_data E) :
    S.row_update_single γ n a (fun ω => β * E ω) = S.row_update_single γ n a E := by
  simp only [row_update_single]
  exact finite_sum_congruence_scaled_grid_lattice_3 fun j _ => by rw [S.g_invariant_under_unit_scaling hγ j.2 β hE]

private theorem shift_rearrangement {E E' : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.def_dense_subspace_set n E) x) (hx' : Cone (S.def_dense_subspace_set n E) x') (hy : Cone (S.def_dense_subspace_set n E') y)
    (hy' : Cone (S.def_dense_subspace_set n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  have c := (S.cone_nonempty_and_members_in_E h₁).2
  have c' := (S.cone_nonempty_and_members_in_E h₂).2
  exact (pythagorean_indep_families ind (c x hx).1 (c x' hx').1 (c _ (hx.box hx')).1 (c x hx).2 (c x' hx').2
    (c' y hy).2 (c' y' hy').2).2.2.symm

private theorem shift_subadditive_bounds (hγ : polynomial_function_family p γ) {χ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : cone_pairing_decomposition.approx_condition_A χ (S.row_update_single γ n a) (S.row_update_single γ n b))
    (s' : cone_pairing_decomposition.approx_condition_A χ (S.row_update_single γ n a') (S.row_update_single γ n b')) :
    cone_pairing_decomposition.approx_condition_A χ (S.row_update_single γ n (a + a')) (S.row_update_single γ n (b + b')) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  have hs := cone_pairing_decomposition.independence_add_scalar_multiple hE χ
  have h₃ := (indep_pair_iff_probabilistic_independence_bounds_3.1 hs).1
  have m := fun {E : saturation_set → ZMod (p ^ n)} (h : proper_analytic_action_data E) => S.cone_of_convolution hγ h
  rw [S.convolution_additive_weighted_sum_generators hγ h₃ a a', S.convolution_additive_weighted_sum_generators hγ h₂ b b', S.convolution_additive_weighted_sum_generators hγ h₁ a a',
    S.shift_rearrangement hs (m h₃ a) (m h₃ a') (m h₂ b) (m h₂ b'),
    S.shift_rearrangement hE (m h₁ a) (m h₁ a') (m h₂ b) (m h₂ b'),
    s E E' hE, s' E E' hE]

theorem monotonicity_of_spherical_average (hγ : polynomial_function_family p γ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ m, measure_minkowski_constructions.tag_of a m ≤ measure_minkowski_constructions.tag_of b m) :
    cone_pairing_decomposition.approx_condition_A χ (S.row_update_single γ n a) (S.row_update_single γ n b) := by
  classical
  let P := fun (A B : Unit × Fin n → ℝ≥0) =>
    cone_pairing_decomposition.approx_condition_A χ (S.row_update_single γ n fun j => A ((), j)) (S.row_update_single γ n fun j => B ((), j))
  have one : ∀ (j : Fin n) (t : ℝ≥0) E, proper_analytic_action_data E →
      S.row_update_single γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E =
        t • S.G γ n (j + 1) E :=
    fun j t E hE => by
      rw [S.convolution_single_coordinate hγ hE j fun k hk =>
          Pi.single_eq_of_ne (fun e => hk (congrArg Prod.snd e)) _,
        Pi.single_eq_same]
  exact cone_pairing_decomposition.induction_from_tail_bound (P := P) 0 (A := fun q => a q.2) (B := fun q => b q.2)
    (fun _ _ _ _ s s' => S.shift_subadditive_bounds hγ s s')
    (fun B E E' _ => by
      change S.row_update_single γ n 0 _ ⊞₂ _ = S.row_update_single γ n 0 _ ⊞₂ _
      rw [S.convolution_zero_vector, S.convolution_zero_vector])
    (fun _ _ _ h => absurd h (Nat.not_lt_zero _))
    (fun _ j j' t h => by
      simpa using (((S.sh γ n (j + 1) (j' + 1) 0 hγ j.2 j'.2 (by simp; omega)).mul χ).smul t).congr
        (one j t) (one j' t))
    fun _ m => hab m

theorem spherical_average_bound_by_scaled_measure (hγ : polynomial_function_family p γ) (le : ∀ μ, γ μ ≤ lam) (a : Fin n → ℝ≥0) :
    Le (S.row_update_single γ n a) fun E => (lam * ∑ j, a j) • gamma_condition W E := by
  classical
  rcases n with _ | n
  · intro E E' _
    rw [Subsingleton.elim a 0, S.convolution_zero_vector, S.convolution_zero_vector]
  set c := ∑ j, a j
  let b : Fin (n + 1) → ℝ≥0 := Pi.single (Fin.last n) c
  have hab : ∀ m, measure_minkowski_constructions.tag_of a m ≤ measure_minkowski_constructions.tag_of b m := fun m => by
    unfold measure_minkowski_constructions.tag_of
    rcases le_or_gt m n with hm | hm
    · rw [Finset.sum_eq_single (f := fun j : Fin (n + 1) => if m ≤ (j : ℕ) then b j else 0)
        (Fin.last n)
        (fun j _ hj => by simp [b, Pi.single_eq_of_ne hj]) (by simp)]
      simpa [b, hm] using Finset.sum_le_sum fun j _ => (by split_ifs <;> simp : _ ≤ a j)
    · exact (Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 fun h => absurd h (by omega)).trans_le
        zero_le
  have le₁ : Le (S.row_update_single γ (n + 1) a) fun E => c • S.G γ (n + 1) (n + 1) E :=
    cone_pairing_decomposition.shifted_le_one_iff_le.1 ((S.monotonicity_of_spherical_average hγ 1 hab).congr (fun _ _ => rfl) fun E hE => by
      rw [S.convolution_single_coordinate hγ hE (Fin.last n) fun j hj => Pi.single_eq_of_ne hj _]
      simp [b])
  have Z_is_equivalence : eqv_and_measurable_structure fun E => c • S.G γ (n + 1) (n + 1) E :=
    ⟨(S.G_satisfies_property hγ le_rfl).eqv.smul c,
      fun E hE => ((S.cone_nonempty_and_members_in_E hE).2 _ (.smul c (S.g_output_in_cone hγ le_rfl E))).1⟩
  have hz : (fun E : saturation_set → ZMod (p ^ (n + 1)) => (lam * c) • gamma_condition W E) = fun E => c • lam • gamma_condition W E :=
    funext fun E => by rw [mul_comm, mul_smul]
  rw [hz]
  exact probabilistic_independence_bounds.Le.trans (S.convolution_equivariance_weighted_sum_generators hγ a).eqv Z_is_equivalence ((W_is_equiv.smul lam).smul c) le₁
    (cone_pairing_decomposition.shifted_le_one_iff_le.1 ((cone_pairing_decomposition.shifted_le_one_iff_le.2 (S.g_bounded_by_scaled_W hγ le le_rfl)).smul c))

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem low_preserves_property (hγ : polynomial_function_family p γ) (j i : ℕ) : measurable_bdd_above_on_Ico p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, polynomial_function_family.integrable_zero_2.1]

theorem existence_of_dominating_sequence (hγ : polynomial_function_family p γ) (hE : proper_analytic_action_data E) (a : Fin n → ℝ≥0) :
    ∃ δ : ℕ → ℝ → ℝ≥0, (∀ i, measurable_bdd_above_on_Ico p (δ i)) ∧
      witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W n E) (S.row_update_single γ n a E) (digit_weighted_sum D n δ E) := by
  let R := fun x y : W.M.F => ∃ j ≤ n, x = S.G γ n j E ∧ y = digit_weighted_sum D n (low γ j) E
  obtain ⟨E', -, ind⟩ := integer_module_rank_bound Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.dep_surjective_index ind.symm
  obtain ⟨weight_inverse_exists, -, -, transitive_via, -⟩ := main_decomposition_properties (D := D) hE hB
  have G : span_structure (weighted_sum_construction_probabilistic_independence_bounds W n E) (box_sum_with_base W n B E) (cone_pairing_decomposition.polynomial_span_set D E) R := by
    refine ⟨weight_inverse_exists, cone_pairing_decomposition.span_is_submodule hE, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact transitive_via δ hδ
    · rintro x y ⟨j, -, -, rfl⟩
      exact ⟨_, low_preserves_property hγ j, rfl⟩
    · rintro x y ⟨j, hj, rfl, rfl⟩
      exact S.g_satisfies_truncated_pairing hγ hj hE
    · rintro x y x' y' ⟨j, hj, rfl, rfl⟩ ⟨j', hj', rfl, rfl⟩
      have term : ∀ i, ∫ μ, (low γ j i μ * low γ j' i μ : ℝ) ∂inverse_measure_on_Ico p =
          if i < min j j' then inner_product_module_map_teichmuller p γ γ else 0 := fun i => by
        by_cases h : i < j <;> by_cases h' : i < j' <;> simp [low, h, h', inner_product_module_map_teichmuller, lt_min_iff]
      rw [(weight_family_linearity (low_preserves_property hγ j) (low_preserves_property hγ j') 1 hE).2.2,
        D.dense_system_measure_is_canonical (by have := S.prime_bound_3; omega),
        Finset.sum_congr rfl fun i _ => term i,
        ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi =>
          ite_eq_right (Finset.mem_range.not.1 hi),
        Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.1 hi), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, S.gram γ γ n j j' E hγ hγ hj hj' hE]
  have span : Span R (S.row_update_single γ n a E)
      (span_of_finset_pairwise Finset.univ fun j : Fin n => a j • digit_weighted_sum D n (low γ (j + 1)) E) :=
    Span.span_of_finset_pairwise fun j _ => .smul _ (.gen ⟨j + 1, j.2, rfl, rfl⟩)
  obtain ⟨δ, hδ, e⟩ := G.span_second_in_B span
  exact ⟨δ, hδ, e ▸ G.span_implies_approximation_span_relation_properties span⟩

end zeta_measure_structure
end entropy_decomposition_determinant.module_map_teichmuller
