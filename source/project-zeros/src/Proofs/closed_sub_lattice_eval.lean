module
public import Proofs.int_matrix_ring_map
public import Proofs.closure_measure_convergence
public import Proofs.empty_module_4

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant
namespace closed_sub_lattice_presentation
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub Matrix ring_like_structure_on_relation

variable {M : finite_strict_complete_distance.{0} ℚ} {T : ring_like_structure_on_relation} {A : Type} {U : A → M.Sub Unit} {V : A → T.Sub Unit}
  {ι κ : Type} [Fintype ι] [Fintype κ]

section
variable (pure : ∀ a, T.is_admissible_sub (V a))
include pure

theorem span_second_in_B {ρ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (a : κ → A) :
    (matrix_image v fun i => V (a i)) ∈ T.C ρ ∧ (matrix_image v fun i => V (a i)) ≤ T.o.pow ρ :=
  ⟨Finset.sup_induction (T.bot_mem' ρ) (fun _ h _ => (T.C ρ).sup_mem h) fun i _ =>
    T.map_preserves _ _ (pure (a i)).1, matrix_sub_le_pow v fun i => (pure (a i)).2.1.trans_eq (ring_like_structure_on_relation.sub_pow_unit_eq_id _)⟩

omit pure in
theorem eval_decomposition_closed_sub_lattice_presentation_3 (d : presentation_data_closed_sub_lattice_presentation A ι) : d.eval V = ((matrix_image d.v fun i => V (d.a i)) ⊓ preimage_2 d.k ⊥).map d.p := by
  simp only [presentation_data_closed_sub_lattice_presentation.eval, id_matrix]

theorem eval_membership_and_bound (d : presentation_data_closed_sub_lattice_presentation A ι) : d.eval V ∈ T.C ι ∧ d.eval V ≤ T.o.pow ι := by
  obtain ⟨hC, ho⟩ := span_second_in_B pure d.v d.a
  exact eval_decomposition_closed_sub_lattice_presentation_3 d ▸ ⟨T.map_preserves _ _ (T.inf_map_2 _ _ hC _ (T.bot_mem' _)),
    map_le_o_pow _ (inf_le_left.trans ho)⟩

theorem eval_trace_difference (d : presentation_data_closed_sub_lattice_presentation A ι) : T.rank_in_subset (T.base_sum_embedding (d.eval V)) =
    T.rank_in_subset (T.base_sum_embedding (matrix_image (fromRows d.k d.p * d.v) fun i => V (d.a i))) -
      T.rank_in_subset (T.base_sum_embedding (matrix_image (d.k * d.v) fun i => V (d.a i))) := by
  obtain ⟨hC, ho⟩ := span_second_in_B pure d.v d.a
  have h₁ := measure_decomposition_via_map (fromRows d.k d.p) hC ho
  have h₂ := measure_decomposition_via_map d.k hC ho
  simp only [sub_map_composition, fromRows_bot_inter, ← inf_assoc] at h₁ h₂
  rw [eval_decomposition_closed_sub_lattice_presentation_3]
  linarith [measure_decomposition_via_map d.p (T.inf_map_2 d.k _ hC ⊥ (T.bot_mem' _)) (inf_le_left.trans ho)]

def mk_from_eval (d : presentation_data_closed_sub_lattice_presentation A ι) : closed_sub T ι := mk_closed_sub (d.eval V) (eval_membership_and_bound pure d).1 (eval_membership_and_bound pure d).2

theorem pure_gen_eval (a : A) : (mk_from_eval pure (presentation_data_closed_sub_lattice_presentation.gen a)).1 = V a :=
  (congrArg T.base_sum_embedding (presentation_data_closed_sub_lattice_presentation.gen_eval_eq_U V a)).trans (closure_of_valid_element_is_self (pure a))

theorem pure_meet_homomorphism (d d' : presentation_data_closed_sub_lattice_presentation A ι) : mk_from_eval pure (d.inf_2 d') = mk_from_eval pure d ⊓ mk_from_eval pure d' :=
  Subtype.ext <| (congrArg T.base_sum_embedding (presentation_data_closed_sub_lattice_presentation.divisibility_gcd_eval V d d')).trans <|
    extreme_closure_inf (eval_membership_and_bound pure d).1 (eval_membership_and_bound pure d).2 (eval_membership_and_bound pure d').1 (eval_membership_and_bound pure d').2

theorem pure_map_matrix (t : Matrix κ ι ℤ) (d : presentation_data_closed_sub_lattice_presentation A ι) : mk_from_eval pure (d.map t) = map_closed_sub t (mk_from_eval pure d) := by
  refine Subtype.ext ((congrArg T.base_sum_embedding ((presentation_data_closed_sub_lattice_presentation.divisibility_map_eval_commutes V t d).trans ?_)).trans
    (extreme_closure_map t (eval_membership_and_bound pure d).1 (eval_membership_and_bound pure d).2).symm)
  rw [id_matrix]
end

theorem sub_map_inequality (t : Matrix κ ι ℚ) (S S' : M.Sub ι) :
    valued_lattice.D1_lt_d (S.map t : M.Sub κ) (S'.map t) ≤ valued_lattice.D1_lt_d S S' :=
  valued_lattice.monotone_lipschitz_distance_bound (fun _ _ => matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono t)
    (fun X Y h => by
      show finite_strict_complete_distance.is_pow_of_succ _ - finite_strict_complete_distance.is_pow_of_succ _ ≤ finite_strict_complete_distance.is_pow_of_succ _ - finite_strict_complete_distance.is_pow_of_succ _
      linarith [finite_strict_complete_distance.rank_map_decomposition t X, finite_strict_complete_distance.rank_map_decomposition t Y, finite_strict_complete_distance.rank_monotone_in_naturals (inf_le_inf_right (preimage_2 t (⊥ : M.Sub κ)) h)]) S S'

private theorem integer_matrix_weight_eq_rational {ρ μ : Type} [Fintype ρ] [Fintype μ] (v : Matrix ρ μ ℤ) (W : μ → M.Sub Unit) :
    weighted_sup_of_submodules v W = matrix_image (matrix_map_int_to_ring ℚ v) W := by rw [finite_strict_complete_distance.sub_as_sup_of_columns]; rfl

theorem stab_induces_quotient_map (gen : ∀ (ι : Type) [Fintype ι], M.sub_approximation_closure (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.is_admissible_sub (V a)) (top : ∃ a, U a = ⊤)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.rank_in_subset (T.base_sum_embedding (matrix_image v fun i => V (a i))) = finite_strict_complete_distance.is_pow_of_succ (weighted_sup_of_submodules v fun i => U (a i))) :
    ∃ f : ∀ (ι : Type) [Fintype ι], M.Sub ι → closed_sub T ι, (∀ a, (f Unit (U a)).1 = V a) ∧
      (∀ (ι : Type) [Fintype ι] (S : M.Sub ι), T.rank_in_subset (f ι S).1 = finite_strict_complete_distance.is_pow_of_succ S) ∧
      (∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), f ι (S ⊓ S') = f ι S ⊓ f ι S') ∧
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
        f κ (S.map (matrix_map_int_to_ring ℚ t)) = map_closed_sub t (f ι S) := by
  have dense (ι : Type) [Fintype ι] (S : M.Sub ι) : S ∈ valued_lattice.epsilon_closure {S | ∃ d : presentation_data_closed_sub_lattice_presentation A ι, d.eval U = S} :=
    fun ε hε => ((gen ι).ge trivial ε hε).imp fun _ ⟨hB, Z_satisfies_relation⟩ => ⟨presentation_data_closed_sub_lattice_presentation.exists_divisibility_representing_submodule top hB, Z_satisfies_relation⟩
  have key (ι : Type) [Fintype ι] : ∃ f : M.Sub ι → closed_sub T ι, (∀ d : presentation_data_closed_sub_lattice_presentation A ι, f (d.eval U) = mk_from_eval pure d) ∧
      (∀ S, valued_lattice.val (f S) = valued_lattice.val S) ∧ ∀ S S', f (S ⊓ S') = f S ⊓ f S' := by
    obtain ⟨f, ext, val, inf⟩ := valued_lattice.base_change_nonempty (L := M.Sub ι) (L' := closed_sub T ι)
      (P := fun S X => ∃ d : presentation_data_closed_sub_lattice_presentation A ι, d.eval U = S ∧ mk_from_eval pure d = X)
      (by
        rintro _ _ ⟨d, rfl, rfl⟩
        show T.rank_in_subset (T.base_sum_embedding _) = finite_strict_complete_distance.is_pow_of_succ _
        rw [eval_trace_difference pure, presentation_data_closed_sub_lattice_presentation.divisibility_length_formula U d, rk, rk, integer_matrix_weight_eq_rational, integer_matrix_weight_eq_rational])
      (by
        rintro _ _ _ _ ⟨d, rfl, rfl⟩ ⟨d', rfl, rfl⟩
        exact ⟨d.inf_2 d', presentation_data_closed_sub_lattice_presentation.divisibility_gcd_eval U d d', pure_meet_homomorphism pure d d'⟩)
      (fun S ε hε => (dense ι S ε hε).elim fun B ⟨⟨d, hd⟩, Z_satisfies_relation⟩ => ⟨B, ⟨_, d, hd, rfl⟩, Z_satisfies_relation⟩)
    exact ⟨f, fun d => ext _ _ ⟨d, rfl, rfl⟩, val, inf⟩
  have iso (ι : Type) [Fintype ι] (S S' : M.Sub ι) :
      valued_lattice.D1_lt_d ((key ι).choose S) ((key ι).choose S') = valued_lattice.D1_lt_d S S' := by
    obtain ⟨-, val, inf⟩ := (key ι).choose_spec
    simp only [valued_lattice.formula_modular_lattice_metric, ← inf, val]
  refine ⟨fun ι _ => (key ι).choose, fun a => ?_, fun ι _ => (key ι).choose_spec.2.1,
    fun ι _ => (key ι).choose_spec.2.2, fun ι κ _ _ t S => valued_lattice.continuous_extension_uniqueness (dense ι)
      (fun X Y => (iso κ _ _).trans_le (sub_map_inequality _ X Y)) (fun X Y => (distance_decreases_under_linear_map t _ _).trans_eq (iso ι X Y)) ?_ S⟩
  · dsimp only
    rw [← presentation_data_closed_sub_lattice_presentation.gen_eval_eq_U U a, (key Unit).choose_spec.1, pure_gen_eval]
  · rintro _ ⟨d, rfl⟩
    rw [← presentation_data_closed_sub_lattice_presentation.divisibility_map_eval_commutes, (key κ).choose_spec.1, (key ι).choose_spec.1, pure_map_matrix]

end closed_sub_lattice_presentation
end entropy_decomposition_determinant
