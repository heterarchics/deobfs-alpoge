module

public import Proofs.int_matrix_ring_homomorphism
public import Proofs.closed_sublattice_weight
public import Proofs.empty_module_2

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant
namespace closed_sub_lattice_presentation
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub Matrix ring_like_structure_on_relation

variable {M : finite_strict_complete_distance.{0} ℚ} {T : ring_like_structure_on_relation} {A : Type} {U : A → M.Sub Unit} {V : A → T.Sub Unit}
  {ι κ : Type} [Fintype ι] [Fintype κ]

section
variable (pure : ∀ a, T.approximation_data_structure_dual_basis_and_approximation (V a))
include pure

theorem span_target_in_B {ρ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (a : κ → A) :
    (span_closed v fun i => V (a i)) ∈ T.C ρ ∧ (span_closed v fun i => V (a i)) ≤ T.o.pow ρ :=
  ⟨matrix_sub_cone_member_in_cone v fun _ => (pure _).1, matrix_span_le_pow v fun _ => (pure _).2.1.trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id _).le⟩

omit pure in
theorem eval_decomposition_formula_closed_sub_lattice_presentation (d : presentation_data_closed_sub_lattice_presentation A ι) : d.eval V = ((span_closed d.v fun i => V (d.a i)) ⊓ reindex_T d.k ⊥).map d.p := by
  rw [presentation_data_closed_sub_lattice_presentation.eval, map_preserves_integer_matrix, map_preserves_integer_matrix, map_preserves_integer_matrix]

theorem eval_poly_in_ring (d : presentation_data_closed_sub_lattice_presentation A ι) : d.eval V ∈ T.C ι ∧ d.eval V ≤ T.o.pow ι := by
  have h := span_target_in_B pure d.v d.a
  rw [eval_decomposition_formula_closed_sub_lattice_presentation]
  exact ⟨T.map_preserves _ _ (T.inf_map_2 _ _ h.1 _ (T.bot_mem' _)), map_le_o_pow _ (inf_le_left.trans h.2)⟩

theorem eval_decomposition_closed_sub_lattice_presentation_2 (d : presentation_data_closed_sub_lattice_presentation A ι) : T.rank_in_subset (T.saturation_2 (d.eval V)) =
    T.rank_in_subset (T.saturation_2 (span_closed (fromRows d.k d.p * d.v) fun i => V (d.a i))) -
      T.rank_in_subset (T.saturation_2 (span_closed (d.k * d.v) fun i => V (d.a i))) := by
  obtain ⟨hX, ho⟩ := span_target_in_B pure d.v d.a
  have h₁ := measure_decomposition_via_map d.k hX ho
  have h₂ := measure_decomposition_via_map (fromRows d.k d.p) hX ho
  have h₃ := measure_decomposition_via_map d.p (T.inf_map_2 d.k _ hX _ (T.bot_mem' _)) (inf_le_left.trans ho)
  rw [inf_assoc, ← kernel_of_from_rows] at h₃
  rw [← matrix_image_map_mul, ← matrix_image_map_mul, eval_decomposition_formula_closed_sub_lattice_presentation]
  linarith

def mk_from_eval (d : presentation_data_closed_sub_lattice_presentation A ι) : closed_sub T ι := mk_closed_sub (d.eval V) (eval_poly_in_ring pure d).1 (eval_poly_in_ring pure d).2

theorem mk_gen_eq_V (a : A) : (mk_from_eval pure (presentation_data_closed_sub_lattice_presentation.gen a)).1 = V a := by
  change T.saturation_2 _ = _
  rw [presentation_data_closed_sub_lattice_presentation.eval_gen_eq_U, closure_of_valid_set_is_self (pure a)]

theorem mk_meet_x (d d' : presentation_data_closed_sub_lattice_presentation A ι) : mk_from_eval pure (d.combine_2 d') = mk_from_eval pure d ⊓ mk_from_eval pure d' := by
  refine Subtype.ext ?_
  change T.saturation_2 _ = T.saturation_2 _ ⊓ T.saturation_2 _
  rw [presentation_data_closed_sub_lattice_presentation.eval_inf, projection_inf (eval_poly_in_ring pure d).1 (eval_poly_in_ring pure d).2 (eval_poly_in_ring pure d').1 (eval_poly_in_ring pure d').2]

theorem mk_map_matrix (t : Matrix κ ι ℤ) (d : presentation_data_closed_sub_lattice_presentation A ι) : mk_from_eval pure (d.map t) = map_closed_sub t (mk_from_eval pure d) := by
  refine Subtype.ext ?_
  change T.saturation_2 _ = T.saturation_2 (Sub.map t (T.saturation_2 _))
  rw [presentation_data_closed_sub_lattice_presentation.eval_map_determinant, map_preserves_integer_matrix, projection_map_commute t (eval_poly_in_ring pure d).1 (eval_poly_in_ring pure d).2]
end

theorem sub_map_distance_le (t : Matrix κ ι ℚ) (S S' : M.Sub ι) :
    valued_lattice.join_meet_val_diff (S.map t : M.Sub κ) (S'.map t) ≤ valued_lattice.join_meet_val_diff S S' :=
  (le_add_of_nonneg_right (valued_lattice.symmetric_rel_nonneg _ _)).trans (finite_strict_complete_distance.dist_map_subadditive t S S')

theorem exists_functor (gen : ∀ (ι : Type) [Fintype ι], M.height_function_structure_valuation_module_main_theorems (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.approximation_data_structure_dual_basis_and_approximation (V a)) (top : ∃ a, U a = ⊤)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.rank_in_subset (T.saturation_2 (span_closed v fun i => V (a i))) = finite_strict_complete_distance.neg_log (weighted_sup_of_submodules v fun i => U (a i))) :
    ∃ f : ∀ (ι : Type) [Fintype ι], M.Sub ι → closed_sub T ι, (∀ a, (f Unit (U a)).1 = V a) ∧
      (∀ (ι : Type) [Fintype ι] (S : M.Sub ι), T.rank_in_subset (f ι S).1 = finite_strict_complete_distance.neg_log S) ∧
      (∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), f ι (S ⊓ S') = f ι S ⊓ f ι S') ∧
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
        f κ (S.map (matrix_map_int_to_ring ℚ t)) = map_closed_sub t (f ι S) := by
  let P : ∀ (ι : Type) [Fintype ι], M.Sub ι → closed_sub T ι → Prop := fun ι _ S X =>
    ∃ d : presentation_data_closed_sub_lattice_presentation A ι, d.eval U = S ∧ mk_from_eval pure d = X
  have val_eq : ∀ (ι : Type) [Fintype ι] {S X}, P ι S X → val X = val S := by
    rintro ι _ _ _ ⟨d, rfl, rfl⟩
    change T.rank_in_subset (T.saturation_2 (d.eval V)) = finite_strict_complete_distance.neg_log (M := M) (d.eval U)
    rw [eval_decomposition_closed_sub_lattice_presentation_2 pure, presentation_data_closed_sub_lattice_presentation.rank_eval_formula, rk, rk, matrix_sub_unit_commutes, matrix_sub_unit_commutes]
  have inf : ∀ (ι : Type) [Fintype ι] {S X S' X'}, P ι S X → P ι S' X' → P ι (S ⊓ S') (X ⊓ X') := by
    rintro ι _ _ _ _ _ ⟨d, rfl, rfl⟩ ⟨d', rfl, rfl⟩
    exact ⟨d.combine_2 d', presentation_data_closed_sub_lattice_presentation.eval_inf U d d', mk_meet_x pure d d'⟩
  have dense : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), S ∈ valued_lattice.norm_of_finset {B | ∃ X, P ι B X} := fun ι _ S ε hε => by
    obtain ⟨B, hB, of_target⟩ := (Set.eq_univ_iff_forall.1 (gen ι) S) ε hε
    obtain ⟨d, rfl⟩ := presentation_data_closed_sub_lattice_presentation.exists_divisor_eval_eq top hB
    exact ⟨_, ⟨_, d, rfl, rfl⟩, of_target⟩
  choose f ext eval_formula_theta h_functor using fun (ι : Type) [Fintype ι] => valued_lattice.symplectic_basis_extend (val_eq ι) (inf ι) (dense ι)
  have realized_L_lipschitz : ∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), valued_lattice.join_meet_val_diff (f ι S) (f ι S') ≤ valued_lattice.join_meet_val_diff S S' := fun ι _ =>
    valued_lattice.sub_map_distance_le (Monotone.of_map_inf (h_functor ι)) (eval_formula_theta ι)
  refine ⟨f, fun a => ?_, eval_formula_theta, h_functor, fun ι κ _ _ t => ?_⟩
  · rw [ext Unit _ _ ⟨presentation_data_closed_sub_lattice_presentation.gen a, presentation_data_closed_sub_lattice_presentation.eval_gen_eq_U U a, rfl⟩, mk_gen_eq_V]
  · refine valued_lattice.lipschitz_extension_to_linear (dense ι) (fun _ _ => (realized_L_lipschitz κ _ _).trans (sub_map_distance_le ..))
      (fun _ _ => (distance_nonexpanding_under_map ..).trans (realized_L_lipschitz ι _ _)) ?_
    rintro _ ⟨_, d, rfl, rfl⟩
    rw [ext ι _ _ ⟨d, rfl, rfl⟩, ext κ _ _ ⟨d.map t, presentation_data_closed_sub_lattice_presentation.eval_map_determinant U t d, rfl⟩, mk_map_matrix]

end closed_sub_lattice_presentation
end entropy_decomposition_determinant
