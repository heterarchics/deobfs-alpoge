module

public import Proofs.exponentiation_tensor_bounds
public import Proofs.uniform_bound_ultrafilter

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.approximation_mod_relations

variable {A B ι κ : Type} {F F' : Flat} {s G : ℝ}

theorem dual_map_involutive (p : euclidean_plane) : negate_second_coord (negate_second_coord p) = p := by
  ext i
  fin_cases i <;> simp [negate_second_coord]

theorem dual_map_linear (t : ℝ) (p : euclidean_plane) : negate_second_coord (t • p) = t • negate_second_coord p := by
  ext i
  fin_cases i <;> simp [negate_second_coord]

theorem down_down_id (e : weighted_family A) : e.rmk_dual.rmk_dual = e :=
  congrArg (fun d => { e with d := d }) (funext fun l => dual_map_involutive (e.d l))

theorem dual_embedding_commutes_with_scaling (e : weighted_family A) (t : ℝ) : (e.loc_scale t).rmk_dual = e.rmk_dual.loc_scale t :=
  congrArg (fun d => { e.loc_scale t with d := d }) (funext fun l => dual_map_linear t (e.d l))

theorem norm_mul_distrib (e : weighted_family A) (f : weighted_family B) : (e.mul f).rmk_dual = e.rmk_dual.mul f.rmk_dual := by
  have hd : (e.mul f).rmk_dual.d = (e.rmk_dual.mul f.rmk_dual).d := by
    funext l
    rcases l with l | l <;> rfl
  exact congrArg (fun d => { e.mul f with d := d }) hd

theorem scale_zero_id (e : weighted_family A) : e.up 0 = e := congrArg (fun w => { e with kronecker_delta_index := w }) (add_zero e.kronecker_delta_index)

theorem equiv_refl_inner_product_convergence (e : weighted_family A) : e.Eqv e := ⟨weighted_family.structure_dominance_transitive_closure.Le_refl e, weighted_family.structure_dominance_transitive_closure.Le_refl e⟩

theorem equiv_symm_inner_product_convergence {e e' : weighted_family A} (h : e.Eqv e') : e'.Eqv e := ⟨h.2, h.1⟩

theorem equiv_trans_inner_product_convergence {e e' e'' : weighted_family A} (h : e.Eqv e') (h' : e'.Eqv e'') : e.Eqv e'' :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

variable [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

theorem eqv_up_compat {e e' : weighted_family A} (h : e.Eqv e') (c : ℝ) : (e.up c).Eqv (e'.up c) := ⟨h.1.up le_rfl, h.2.up le_rfl⟩

theorem eqv_norm_compat {e e' : weighted_family A} (h : e.Eqv e') : e.rmk_dual.Eqv e'.rmk_dual := ⟨h.1.rmk_dual, h.2.rmk_dual⟩

theorem eqv_mul_compat_equivalence_correlation_flat_eval {e e' : weighted_family A} {f f' : weighted_family B} (h : e.Eqv e') (h' : f.Eqv f') : (e.mul f).Eqv (e'.mul f') :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem norm_preserved_equivalence_correlation_flat_eval {e : weighted_family A} (h : e.witt_vector_construction_2) : e.rmk_dual.witt_vector_construction_2 := equiv_trans_inner_product_convergence (eqv_norm_compat h) weighted_family.canonical_well_behaved

theorem ex_respects_eqv (hG : 0 < G) {t t' u u' : weighted_family A} (ht : t.Eqv t') (hu : u.Eqv u') :
    (computable_pair_computable_function_closure_5_2 s t u).ex F G = (computable_pair_computable_function_closure_5_2 s t' u').ex F G :=
  le_antisymm ((entailment_congruence_indexed_norm_entropy_fiber_2 ht.1 hu.1).ex_upper_bound_probabilistic_independence_bounds_2 F hG) ((entailment_congruence_indexed_norm_entropy_fiber_2 ht.2 hu.2).ex_upper_bound_probabilistic_independence_bounds_2 F hG)

theorem matrix_ex_respects_eqv (hG : 0 < G) {b b' : κ → weighted_family A} {a a' : ι → weighted_family A} (hb : ∀ k, (b k).Eqv (b' k))
    (ha : ∀ i, (a i).Eqv (a' i)) (m : Matrix κ ι ℚ) : (onepoint_action s b a m).ex F G = (onepoint_action s b' a' m).ex F G :=
  le_antisymm ((entailment_congruence_indexed_norm_entropy_fiber_3 (fun k => (hb k).1) (fun i => (ha i).1) m).ex_upper_bound_probabilistic_independence_bounds_2 F hG)
    ((entailment_congruence_indexed_norm_entropy_fiber_3 (fun k => (hb k).2) (fun i => (ha i).2) m).ex_upper_bound_probabilistic_independence_bounds_2 F hG)

theorem ex_swap_symmetry (hm : flat_equivalence F F') (t u : weighted_family A) : (computable_pair_computable_function_closure_5_2 s t u.rmk_dual).ex F G = (computable_pair_computable_function_closure_5_2 s u t.rmk_dual).ex F' G := by
  rw [← unit_reduces_to, ← unit_reduces_to, ex_duality_transpose hm, Matrix.transpose_one]
  simp only [down_down_id]

theorem ex_monotone_neg (hG : 0 < G) {τ : weighted_family A} (hτ : τ.power_param F ≤ 0) (u : weighted_family A) :
    (computable_pair_computable_function_closure_5_2 s τ u).ex F G ≤ (computable_pair_computable_function_closure_5_2 s (weighted_family.delta_family A) u).ex F G := by
  have h_k_g_snd : ((computable_pair_computable_function_closure_5_2 0 τ (weighted_family.delta_family A)).shift !₂[0, s]).ex F G ≤ 1 := by
    unfold flat_instance_indexed_norm_entropy_fiber.ex
    split_ifs with h
    · exact zero_le_one
    · rw [flat_instance_indexed_norm_entropy_fiber.shift_entropy_invariance F (computable_pair_computable_function_closure_5_2 0 τ (weighted_family.delta_family A)) h]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hτ hG.le)
  refine ((ex_zero_shift_decomposition s τ u).ex_upper_bound_probabilistic_independence_bounds_2 F hG).trans ?_
  rw [flat_instance_indexed_norm_entropy_fiber.ex_mul_multiplicative_flat_instance_energy]
  exact mul_le_of_le_one_right (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 F G _) h_k_g_snd

theorem tendsto_snd_prod_ultrafilter {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) :
    Tendsto Prod.snd (ultrafilter_prod 𝒟 𝒱 : Filter (D × S)) 𝒱 :=
  fun _ hp => ultrafilter_prod_eventually_iff.2 (Eventually.of_forall fun _ => hp)

theorem filter_le_atTop_equivalence_correlation_flat_eval : (ultrafilter_on_naturals : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

variable {C R : Type} (r : tagged_rmk C R)

theorem norm_pair_commute (c : C) (k : R) : r.rmk_dual.one_2 ⟨c, 0⟩ ⟨k, 0⟩ = r.one_2 ⟨k, 0⟩ ⟨c, 0⟩ := by
  simp only [norm_structure_indexed_norm_entropy_fiber.one_2, norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec, Matrix.transpose_one, Function.comp_def, Tag.int_neg_primrec, neg_zero]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.approximation_mod_relations
