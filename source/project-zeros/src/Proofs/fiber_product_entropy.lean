module

public import Proofs.locality_component_data
public import Proofs.bilinear_apply_coproduct

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_product_tensor_decomposition
open weighted_family
open Flat (eval_subst_valuation)
variable {A B M ι κ : Type} [Fintype M] [Fintype ι] [Fintype κ] (F : Flat) {s G R : ℝ}

theorem entropy_bound_with_exp_factor (a : flat_instance_indexed_norm_entropy_fiber) (v₀ : a.V) (c : a.X v₀ → M) [Nonempty M] (Y : M → flat_instance_indexed_norm_entropy_fiber) (hY : ∀ m, (Y
    m).T ≠ 0)
    (hR : 0 ≤ R) (hq : ∀ m v, dist ((Y m).y v) (a.y v₀) ≤ R) (hG : 0 < G) : (a.extend_by_choice v₀ c Y).ex F
        G ≤
      (a.add_vertex_weight v₀ fun x => (Y (c x)).flat_energy F).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card
          M) / G) := by
  classical
  have key := flat_instance_indexed_norm_entropy_fiber.substitution_exponential_lower_bound F a {v₀}
    (Function.update (β := fun v => a.X v → M) (fun _ _ => Classical.arbitrary M) v₀ c)
    (fun _ _ u hu w hw => by rw [mem_singleton.1 hu, mem_singleton.1 hw]) (mem_singleton_self v₀) Y
        hY hG
  rw [Function.update_self] at key
  have hV : eval_subst_valuation (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y
      p.2) ≤
      Real.pi * R := by
    refine (approx_bound_indexed_norm_entropy_fiber _ (fun _ => a.y v₀) hR ?_).trans_eq (by rw [constant_zero_indexed_norm_entropy_fiber, zero_add])
    rintro (⟨v, boolean_component_weight⟩ | ⟨m, v⟩)
    · simpa [mem_singleton.1 boolean_component_weight] using hR
    · exact hq m v
  have h0 := nonneg_indexed_norm_entropy_fiber_4 fun v : ({v₀} : Finset a.V) => a.y v
  have hl := Real.log_natCast_nonneg (Fintype.card M)
  refine key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 ..))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hl) hG.le

open Classical in
def fiber_product_construction (Y : M → flat_instance_indexed_norm_entropy_fiber) : weighted_family M where
  L := Σ m, (Y m).V
  X p := Option ((Y p.1).X p.2)
  T m := flat_instance_indexed_norm_entropy_fiber.marginalize_to_index (X := fun m => (Y m).X) m (Y m).T
  d p := (Y p.1).y p.2
  wt p o := o.elim 0 ((Y p.1).wt p.2)
  kronecker_delta_index := 0

def lift_edge_labeling (Y : M → flat_instance_indexed_norm_entropy_fiber) (m : M) (y : ∀ v, (Y m).X v) : ∀ p, (fiber_product_construction Y).X p :=
  fun p => pair_shift (fun m => end_base_change_alg_hom (Y m)) m y (some p)

theorem transformed_T_expansion (Y : M → flat_instance_indexed_norm_entropy_fiber) (m : M) (z) : (fiber_product_construction Y).T m z = ∑ y, Z_F_family (z = lift_edge_labeling Y m y) * (Y m).T y :=
    by
  have key := fiber_sum_decomposition_tensor_product_filtration (fun m => end_base_change_alg_hom (Y m)) (m, ()) fun | none => m | some p => z p
  refine ((ite_eq_left rfl).symm.trans key).trans (sum_congr rfl fun y _ => ?_)
  refine congrArg (Z_F_family · * _) (propext ⟨fun h => funext fun p => congrFun h (some p), ?_⟩)
  rintro rfl
  funext o
  cases o <;> rfl

theorem additive_decomposition_fiber_product_tensor_decomposition (Y : M → flat_instance_indexed_norm_entropy_fiber) (m : M) (y) : (Y m).kronecker_delta_index + (fiber_product_construction Y).step_integral (lift_edge_labeling Y m y) = (Y m).step_integral y
    := by
  have h := Fintype.sum_option fun o => (block_diagonal_matrix_house_bound_infrastructure fun m => end_base_change_alg_hom (Y m)).wt o (pair_shift _ m y o)
  refine Eq.trans ?_ (section_projection_matches_fiber (a := fun m => end_base_change_alg_hom (Y m)) y)
  exact (add_assoc ..).symm.trans (congrArg (· + (0 : ℝ)) h.symm)

theorem shift_by_g (a : ι → weighted_family A) (g : ι → ℝ) (z) :
    (block_diagonal_matrix_house_bound_infrastructure fun i => (a i).up (g i)).step_integral z = (block_diagonal_matrix_house_bound_infrastructure a).step_integral z + g (z none) := by
  have h1 := Fintype.sum_option fun o => (block_diagonal_matrix_house_bound_infrastructure fun i => (a i).up (g i)).wt o (z o)
  have h2 := Fintype.sum_option fun o => (block_diagonal_matrix_house_bound_infrastructure a).wt o (z o)
  refine (add_zero _).trans (h1.trans (Eq.symm ?_))
  exact (congrArg (· + g (z none)) ((add_zero _).trans h2)).trans (add_right_comm ..)

variable (a : ι → weighted_family A) (c : ι → M) (Y : M → flat_instance_indexed_norm_entropy_fiber)

def eval_at_o : weighted_family (ι × A) := ((block_diagonal_matrix_house_bound_infrastructure fun i => (a i).up (Y (c i)).kronecker_delta_index).mul (fiber_product_construction Y)).preimage_2 fun ω => (ω, c
    ω.1)

theorem lifted_pair_locus (hc : ∀ i j, (Y (c j)).V → c j = c i → j = i) :
    (block_diagonal_matrix_house_bound_infrastructure fun i => coproduct_filter_object (a i) (Y (c i))).Loc (eval_at_o a c Y) := by
  refine locality_via_retraction (e := eval_at_o a c Y)
    (fun i y => Sum.rec (pair_shift a i fun l => y (.inl l)) (lift_edge_labeling Y (c i) fun v => y (.inr v))) (fun ω
        x => ?_)
    (fun i y => ?_) (fun x => fun | none => x (.inl none) | some ⟨i, .inl l⟩ => x (.inl (some ⟨i,
        l⟩))
                                  | some ⟨i, .inr v⟩ => x (.inr ⟨c i, v⟩)) ?_
    fun i y => (section_characterization _).2 ⟨rfl, ?_, ?_⟩
  · refine (congrArg₂ (· * ·) (fiber_sum_decomposition_tensor_product_filtration a ω fun l => x (.inl l)) (transformed_T_expansion Y (c ω.1) fun l => x (.inr
      l))).trans
      ((sum_split_sum_type_circuit_complexity_encoding_2 (X := (coproduct_filter_object (a ω.1) (Y (c ω.1))).X) _ _).symm.trans (sum_congr rfl fun y _ =>
          ?_))
    refine (mul_mul_mul_comm ..).trans (congrArg (· * _) ((indicator_conjunction_multiplicative ..).symm.trans (congrArg Z_F_family
        (propext ?_))))
    refine ⟨fun h => funext ?_, by rintro rfl; exact ⟨rfl, rfl⟩⟩
    rintro (l | l)
    exacts [congrFun h.1 l, congrFun h.2 l]
  · refine Eq.ge ((mul_eval_add (block_diagonal_matrix_house_bound_infrastructure fun i => (a i).up (Y (c i)).kronecker_delta_index) (fiber_product_construction Y) _).trans ?_)
    refine (congrArg (· + _) (shift_by_g a (fun i => (Y (c i)).kronecker_delta_index) (pair_shift a i fun l => y (.inl
        l)))).trans ?_
    exact (add_assoc ..).trans ((congrArg₂ (· + ·) (section_projection_matches_fiber _) (additive_decomposition_fiber_product_tensor_decomposition ..)).trans (evaluation_sum_decomposition_fiber_product_tensor_decomposition
        ..).symm)
  · rintro (_ | ⟨i, l | v⟩) x x' h
    exacts [h (.inl none) rfl, h (.inl (some ⟨i, l⟩)) rfl, h (.inr ⟨c i, v⟩) rfl]
  · rintro j (l | v) hj
    exacts [update_off_index_is_none _ hj l, update_off_index_is_none (a := fun m => end_base_change_alg_hom (Y m)) _ (mt (hc i j v) hj) v]
  · rintro (l | v)
    exacts [update_at_index_gives_value _ l, update_at_index_gives_value (a := fun m => end_base_change_alg_hom (Y m)) _ v]

variable [Fintype A] [Fintype B]

theorem evaluation_bound_inr_none (t : weighted_family B) (k : B → ι × A → ℚ) :
    (link_exists_lift s t (eval_at_o a c Y) k).structure_dominance_transitive_closure ((link_exists_lift s t (block_diagonal_matrix_house_bound_infrastructure a) k).extend_by_choice (.inr none) c Y) := by
  refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.of_factorization
    (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr p => .inr (.inr p)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_)
        fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl
        fun α _ => ?_)))
    refine (mul_assoc ..).trans (congrArg _ ?_)
    by_cases h : z (.inr (.inl none)) = α.1
    · exact congrArg (fun i => _ * (fiber_product_construction Y).T (c i) fun p => z (.inr (.inr p))) h
    · have h0 := bundle_T_vanishes_off_diagonal (a := a) (z := fun l => z (.inr (.inl l))) h
      exact (mul_eq_zero_of_left h0 _).trans (mul_eq_zero_of_left h0 _).symm
  · refine Eq.le ((bifunctor_section_eval ..).trans (Eq.symm ((flat_instance_fiber_sigma.tree_split_potential_decomposition ..).trans
      ((congrArg (· + _) (bifunctor_section_eval ..)).trans ?_))))
    refine (add_assoc ..).trans (congrArg _ (Eq.symm ((mul_eval_add _ (fiber_product_construction Y) _).trans ?_)))
    exact (congrArg (· + _) (shift_by_g a (fun i => (Y (c i)).kronecker_delta_index) _)).trans
      ((add_assoc ..).trans (congrArg _ (congrArg _ (add_zero _))))

theorem main_exponential_bound_fiber_product_tensor_decomposition [Nonempty M] (t : weighted_family B) (k : B → ι × A → ℚ) (hc : ∀ i j, (Y (c j)).V → c j
    = c i → j = i)
    (hY : ∀ m, (Y m).T ≠ 0) (hR : 0 ≤ R) (hq : ∀ m v, ‖(Y m).y v‖ ≤ R) (hG : 0 < G) :
    (link_exists_lift s t (block_diagonal_matrix_house_bound_infrastructure fun i => coproduct_filter_object (a i) (Y (c i))) k).ex F G ≤
      (link_exists_lift s t (block_diagonal_matrix_house_bound_infrastructure fun i => (a i).up ((Y (c i)).flat_energy F)) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  have gaussian_theta_hyp : ((link_exists_lift s t (block_diagonal_matrix_house_bound_infrastructure a) k).add_vertex_weight (.inr none) fun x => (Y (c x)).flat_energy F).structure_dominance_transitive_closure
      (link_exists_lift s t (block_diagonal_matrix_house_bound_infrastructure fun i => (a i).up ((Y (c i)).flat_energy F)) k) := by
    refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.of_factorization id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun z => ?_) fun z _ =>
        ?_
    · rw [prod_const_one, one_mul]
      rfl
    · refine ((flat_instance_fiber_sigma.tree_potential_shift_additive ..).trans ((congrArg (· + _) (bifunctor_section_eval ..)).trans
        ((add_assoc ..).trans ?_))).le
      exact Eq.symm ((bifunctor_section_eval ..).trans (congrArg _ (shift_by_g a (fun i => (Y (c i)).flat_energy F) _)))
  have step := (pair_loc_respects_loc (s := s) (Loc.norm_self_le t) (lifted_pair_locus a c Y hc) k).g_S_bound.trans (evaluation_bound_inr_none a
      c Y t k)
  have Z_satisfies_relation := entropy_bound_with_exp_factor F (link_exists_lift s t (block_diagonal_matrix_house_bound_infrastructure a) k) (.inr none) c Y hY hR
    (fun m v => (dist_zero_right _).trans_le (hq m v)) hG
  exact ((step.dominates_ex_le F hG).trans Z_satisfies_relation).trans
    (mul_le_mul_of_nonneg_right (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.dominates_ex_le F gaussian_theta_hyp hG) (Real.exp_pos _).le)

private def stab_one : flat_instance_indexed_norm_entropy_fiber := { flat_instance_indexed_norm_entropy_fiber.stdBasis_x Unit (Empty.elim : Empty → euclidean_plane) with T := fun _ => 1 }

private theorem self_evaluation_bound (e : weighted_family A) : e.structure_dominance_transitive_closure (coproduct_filter_object e stab_one) := by
  refine structure_dominance_transitive_closure.of_factorization (Sum.elim id Empty.elim) (Sum.rec (fun _ => rfl) fun v => v.elim)
    (fun l => Or.inr ⟨.inl l, rfl⟩) (fun _ _ => 1) (Sum.rec (fun _ => id) fun v => v.elim) (fun ω z
        => ?_)
    fun ω z _ => ?_
  · rw [prod_const_one, one_mul]
    exact (mul_one _).symm
  · exact Eq.ge ((evaluation_sum_decomposition_fiber_product_tensor_decomposition ..).trans ((congrArg _ ((add_zero _).trans sum_const_zero)).trans
      (add_zero _)))

omit [Fintype A] in
private theorem up_composition_lemma (e : weighted_family A) (c c' : ℝ) : (e.up c).up c' = e.up (c + c') :=
  congrArg (fun w => { e with kronecker_delta_index := w }) (add_assoc ..)

theorem single_step_exponential_bound {r r' : weighted_family A} {Y : flat_instance_indexed_norm_entropy_fiber} (h : r'.structure_dominance_transitive_closure (coproduct_filter_object r Y)) (hY : Y.T ≠ 0) (hR : 0
    ≤ R)
    (hq : ∀ v, ‖Y.y v‖ ≤ R) (hG : 0 < G) (w : ℝ) (b : κ → weighted_family A) (a : ι → weighted_family A) (m : Matrix
        (Option κ) ι ℚ) :
    (onepoint_action s (fun o => o.elim (r'.up w) b) a m).ex F G ≤
      (onepoint_action s (fun o => o.elim (r.up (w + Y.flat_energy F)) b) a m).ex F G * Real.exp (Real.pi * R *
          Real.log 2 / G) := by
  have h1 : stab_one.T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (), one_ne_zero⟩
  have h2 : stab_one.flat_energy F = 0 := flat_instance_fiber_sigma.empty_type_mul_eq_base F ⟨Empty.elim⟩ h1
  have key := main_exponential_bound_fiber_product_tensor_decomposition F (s := -s) (fun o : Option κ => o.elim (r.up w) b) Option.isSome
    (fun μ => cond μ stab_one Y) (block_diagonal_matrix_house_bound_infrastructure a) (fun α β => Z_F_family (β.2 = α.2) * m β.1 α.1)
    (by rintro (_ | i) (_ | j) v boolean_component_weight; exacts [rfl, v.elim, absurd boolean_component_weight Bool.false_ne_true, v.elim])
    (by rintro (_ | _); exacts [hY, h1]) hR (by rintro (_ | _) v; exacts [hq v, v.elim]) hG
  rw [← ex_pair_negation_symmetry, ← ex_pair_negation_symmetry, Fintype.card_bool, Nat.cast_ofNat] at key
  rw [matrix_transform_evaluation, matrix_transform_evaluation, flat_instance_indexed_norm_entropy_fiber.ex_upper_equals_lift, flat_instance_indexed_norm_entropy_fiber.ex_upper_equals_lift, mul_assoc]
  refine mul_le_mul_of_nonneg_left (((pair_respects (map_preserves_tensor_product_filtration ?_) (structure_dominance_transitive_closure.norm_self_le _) _).dominates_ex_le F hG).trans
      (key.trans
    (mul_le_mul_of_nonneg_right ((pair_respects (map_preserves_tensor_product_filtration ?_) (structure_dominance_transitive_closure.norm_self_le _) _).dominates_ex_le F hG) (Real.exp_pos
        _).le)))
    (Real.exp_pos _).le
  · rintro (_ | k)
    exacts [up_commutes_with_combination r Y w ▸ h.up le_rfl, self_evaluation_bound _]
  · rintro (_ | k)
    · exact up_composition_lemma r w _ ▸ structure_dominance_transitive_closure.norm_self_le _
    · simpa [weighted_family.up, h2] using structure_dominance_transitive_closure.norm_self_le (b k)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_product_tensor_decomposition
