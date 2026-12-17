import Proofs.diophantine_index_construction
import Proofs.homogeneous_poly_hypothesis

open scoped NNReal
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework
open bounded_height_framework.G (partition_block is_norm_on_R2)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)

private theorem prime_is_unit_in_zmod_pow {P q : Nat.Primes} (h : P ≠ q) (n : ℕ) :
    IsUnit ((q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
  (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right n <|
    (Nat.coprime_primes q.2 P.2).2 fun e => h (Subtype.ext e.symm)

private theorem conjugation_action_identity_diophantine_approximation_construction {Γ : Type} (g h : exists_renaming_subgroup) (X : product_finite_type → Γ) :
    loc_rename (g * h * g⁻¹) (loc_rename g X) = loc_rename g (loc_rename h X) := by
  funext ω
  change X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

section valuation_pullback_relations
variable {ι : Type} {dep : ι → ℕ} {N q : ℕ}

private def triangular_endomorphism_diophantine_approximation_construction (u c : ι → ZMod N) : (is_norm_on_R2 dep → ZMod N) →+ (is_norm_on_R2 dep → ZMod N) where
  toFun v
    | (β, false) => v (β, false) + c (G.partition_block.fst_2 β) * v (β, true)
    | (β, true) => u (G.partition_block.fst_2 β) * v (β, true)
  map_zero' := by funext ⟨β, b⟩; cases b <;> simp
  map_add' v w := by funext ⟨β, b⟩; cases b <;> simp <;> ring

private theorem triangular_map_surjective_diophantine_approximation_construction (u c : ι → ZMod N) (hu : ∀ l, IsUnit (u l)) :
    Function.Surjective (triangular_endomorphism_diophantine_approximation_construction (dep := dep) u c) := by
  intro w
  let x : partition_block dep → ZMod N := fun β => ((hu (G.partition_block.fst_2 β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)
  refine ⟨fun
    | (β, false) => w (β, false) - c (G.partition_block.fst_2 β) * x β
    | (β, true) => x β, ?_⟩
  funext ⟨β, b⟩; cases b
  · change w (β, false) - c (G.partition_block.fst_2 β) * x β + c (G.partition_block.fst_2 β) * x β = w (β, false)
    ring
  · change u (G.partition_block.fst_2 β) * (_ * w (β, true)) = w (β, true)
    rw [← mul_assoc, (hu _).mul_val_inv, one_mul]

private theorem equals_triangular_map (algebraic_structure_data_centralizer_adjoin_approximation : ι → ℕ) (z : ι → ℤ)
    (E : is_norm_on_R2 dep → product_finite_type → ZMod N) (ω : product_finite_type) :
    (fun α => modular_transform q algebraic_structure_data_centralizer_adjoin_approximation z E α ω) =
      triangular_endomorphism_diophantine_approximation_construction (fun l => (q : ZMod N) ^ algebraic_structure_data_centralizer_adjoin_approximation l) (fun l => (z l : ZMod N)) (E · ω) := by
  funext ⟨β, b⟩; cases b <;> rfl

end valuation_pullback_relations

theorem inverse_group_action_preserves_bound {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {dep : ι → ℕ} {F : is_norm_on_R2 dep → integer_field_index} {z : ι → ℤ}
    {g : exists_renaming_subgroup} {y : A.M.F} {e p p' m : ℝ} (hF : ∀ α, Loc (F α))
    (hoff : disagreement_probability_le (apply_function_to_family g F) (G.step_update dep z F) p')
    (hy : group_action_approximation.uniform_approx_condition S F y e (p + p') m) : group_action_approximation.uniform_approx_condition S F (g⁻¹ • y) e p m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, encoding_additive_under_closeness_encoding_approximation_entropy, encoding_invariant_under_renaming_encoding_approximation_entropy, encoding_preserved_under_surjective_homomorphism_encoding_approx, -⟩ :=
      main_hypothesis_holds_multivariate_polynomial_homogeneous_3
  obtain ⟨B, hB, hP⟩ := hy
  refine ⟨B, hB, fun P h_meromorphic_entries theta_in_nonunits E hE => ?_⟩
  let N := (P : ℕ) ^ n
  have h_witt_in_filter := encoding_additive_under_closeness_encoding_approximation_entropy _ (apply_function_to_family g F) (G.step_update dep z F) _ p p' (encoding_invariant_under_renaming_encoding_approximation_entropy _ F E p hE hF g) hoff
  let Φ := triangular_endomorphism_diophantine_approximation_construction (dep := dep) (N := N) (fun _ => 1) fun l => ((-z l : ℤ) : ZMod N)
  have hcast : ∀ ω, Φ (fun α => ((G.step_update dep z F α ω : ℤ) : ZMod N)) =
      fun α => ((F α ω : ℤ) : ZMod N) := by
    intro ω
    funext ⟨β, b⟩
    cases b
    · change (((F (β, false) + z (G.partition_block.fst_2 β) • F (β, true)) ω : ℤ) : ZMod N) +
          ((-z (G.partition_block.fst_2 β) : ℤ) : ZMod N) * ((F (β, true) ω : ℤ) : ZMod N) =
        ((F (β, false) ω : ℤ) : ZMod N)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · exact one_mul _
  obtain ⟨w, hw, hd⟩ := hP P h_meromorphic_entries theta_in_nonunits _ <|
    encoding_preserved_under_surjective_homomorphism_encoding_approx _ (G.step_update dep z F) (fun α => loc_rename g (E α)) (p + p') F Φ h_witt_in_filter
      (triangular_map_surjective_diophantine_approximation_construction _ _ fun _ => isUnit_one) hcast
  refine ⟨g⁻¹ • w, fun h hh => ?_, ?_⟩
  · have hk : (g * h * g⁻¹) • w = w := hw _ fun β => funext fun ω =>
      congrArg (fun v => Φ v β) <| funext fun α =>
        congrFun ((conjugation_action_identity_diophantine_approximation_construction g h (E α)).trans (congrArg (loc_rename g) (hh α))) ω
    rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
  · rwa [show A.res_functorial_map P (g⁻¹ • y) = g⁻¹ • A.res_functorial_map P y from adelic_structure.equivariant_under_to P g⁻¹ y,
      _root_.dist_smul]

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {N q : ℕ} [NeZero N]

theorem preserves_independence_diophantine_approximation_construction (algebraic_structure_data_centralizer_adjoin_approximation : ι → ℕ) (z : ι → ℤ) (E : is_norm_on_R2 dep → product_finite_type → ZMod N)
    (hq : IsUnit (q : ZMod N)) (hE : uniform_random_variable fun ω α => E α ω) :
    uniform_random_variable fun ω α => modular_transform q algebraic_structure_data_centralizer_adjoin_approximation z E α ω := by
  have hs := triangular_map_surjective_diophantine_approximation_construction (dep := dep) (fun l => (q : ZMod N) ^ algebraic_structure_data_centralizer_adjoin_approximation l)
    (fun l => (z l : ZMod N)) fun l => hq.pow _
  convert hE.comp (probabilistic_independence_bounds.surj_hom_preserves_independence _ hs) using 1
  funext ω
  exact equals_triangular_map algebraic_structure_data_centralizer_adjoin_approximation z E ω

omit [DecidableEq ι] [Fintype ι] in
theorem unit_scaling_eval_eq (algebraic_structure_data_centralizer_adjoin_approximation : ι → ℕ) (z : ι → ℤ) (E : is_norm_on_R2 dep → product_finite_type → ZMod N)
    (hq : IsUnit (q : ZMod N)) (y : ι → ZMod N) (hy : ∀ l, (q : ZMod N) ^ algebraic_structure_data_centralizer_adjoin_approximation l * y l = z l) :
    G.step_update dep y (modular_transform q algebraic_structure_data_centralizer_adjoin_approximation 0 E) = modular_transform q algebraic_structure_data_centralizer_adjoin_approximation z E := by
  funext ⟨β, b⟩
  cases b
  · funext ω
    change E (β, false) ω + ((0 : ι → ℤ) (G.partition_block.fst_2 β) : ZMod N) * E (β, true) ω +
        y (G.partition_block.fst_2 β) * ((q : ZMod N) ^ algebraic_structure_data_centralizer_adjoin_approximation (G.partition_block.fst_2 β) * E (β, true) ω) =
      E (β, false) ω + (z (G.partition_block.fst_2 β) : ZMod N) * E (β, true) ω
    rw [← hy]
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, add_zero]
    ring
  · rfl

end Frame

namespace construction_data_diophantine_approximation_construction
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : parameter_data_structure d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : construction_data_diophantine_approximation_construction K dep τ)

theorem predicate_holds_for_constructed_object (z : ι → ℤ) (s t : partition_block dep → ℝ≥0) (b : ℝ) :
    a.galois_invariance_property (a.build_step_family z s t b) := by
  intro P hP h_pow_bound_3 E hE h hh
  have hF := preserves_independence_diophantine_approximation_construction a.index_to_nat z E (prime_is_unit_in_zmod_pow h_pow_bound_3 n) hE
  obtain ⟨_, _, hz⟩ := (K.level.isExact P hP).zeta
  have hfix : (fun α => loc_rename h (modular_transform a.q a.index_to_nat z E α)) =
      modular_transform a.q a.index_to_nat z E := by
    funext ⟨β, b⟩ ω
    cases b
    · change loc_rename h (E (β, false)) ω + _ * loc_rename h (E (β, true)) ω =
        E (β, false) ω + _ * E (β, true) ω
      rw [hh, hh]
    · change _ * loc_rename h (E (β, true)) ω = _ * E (β, true) ω
      rw [hh]
  change ((A.res P).act.hom h).app Unit
      ((K.level.greedy_basis_prop P (modular_transform a.q a.index_to_nat z E) (G.wt dep s t)).step b) =
    (K.level.greedy_basis_prop P (modular_transform a.q a.index_to_nat z E) (G.wt dep s t)).step b
  rw [← admissible_structure_entropy_decomposition_determinant.admissible_smul_step_commutes, ← admissible_structure_entropy_decomposition_determinant.admissible_smul_unfold, hz.r_equivariance_under_sl2z _ _ h hF, hfix]

theorem predicate_preserved_under_eval {α : Type} (U : α → sub_unit_condition A n (is_norm_on_R2 dep)) (x : boolean_formula α)
    (hU : ∀ i, a.galois_invariance_property (U i)) :
    a.galois_invariance_property fun P E => x.eval fun i => U i P E := by
  intro P hP h_pow_bound_3 E hE h hh
  induction x with
  | atom i => exact hU i P hP h_pow_bound_3 E hE h hh
  | sup x y ihx ihy => exact (matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_sup_hom_submodule_lattice_action_2 _ _ _).trans (congrArg₂ (· ⊔ ·) ihx ihy)
  | inf x y ihx ihy => exact (matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_inf_hom_submodule_lattice_action_2 _ _ _).trans (congrArg₂ (· ⊓ ·) ihx ihy)

end construction_data_diophantine_approximation_construction

end multivariate_polynomial_homogeneous.scale_params
