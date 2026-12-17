module
public import Proofs.finitely_gen_submodule
import Proofs.gauss_sum_module_generators

@[expose] public section
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {N N₀ : cost_structure p m}

private theorem strict_order_reflexive_transitive_closure (hN : N.FG) (le : N₀ ≤ N) : Relation.ReflTransGen (· ⋖ ·) N₀ N := by
  have fin : (N : Set (localization_at_prime_derivation_existence_localization p m)).Finite := fg_iff_finite_x.1 hN
  refine covering_interval_codimension_generators.finite_interval_implies_covers (.of_finite_image (f := SetLike.coe) ?_ SetLike.coe_injective.injOn) le
  refine fin.finite_subsets.subset ?_
  rintro _ ⟨M, hM, rfl⟩
  exact hM.2

omit [Fact p.Prime] in
private theorem low_equals (d : ℕ) : low p m d = const_map_witt_vector_valuation_filtration_2 (1 : transfer_structure_congruence p m) fun _ : Fin d => m + 1 := by
  have gen : ∀ l : Fin d, covering_interval_codimension_generators.gen (1 : transfer_structure_congruence p m) (fun _ => m + 1) l = single_finsupp_probabilistic_independence_bounds l := fun l => by
    rw [covering_interval_codimension_generators.gen, Nat.sub_self, pow_zero, one_smul]
    rfl
  refine le_antisymm ?_ (covering_interval_codimension_generators.quadratic_form_lower_bound_analysis_matrix_tools.2 fun l => gen l ▸ Finsupp.single_mem_supported _ 1 l.2)
  rw [low, Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact Set.mem_of_eq_of_mem (gen ⟨l, hl⟩).symm (covering_interval_codimension_generators.gen_mem_span 1 _ ⟨l, hl⟩)

theorem height_equality_existence {d : ℕ} (h : N ≤ low p m d) : ∃ (g : transfer_structure_congruence p m) (j : Fin d → ℕ),
    eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g d ∧ eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g⁻¹ d ∧ (∀ l, j l ≤ m + 1) ∧ N = const_map_witt_vector_valuation_filtration_2 g j := by
  have chain := strict_order_reflexive_transitive_closure (low_is_fg d) h
  clear h
  induction chain using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨1, _, conditional_lift_independence.identity_is_triangular d, conditional_lift_independence.triangular_inv (conditional_lift_independence.identity_is_triangular d), fun _ => le_rfl, low_equals d⟩
  | head val_compatibility _ ih =>
    obtain ⟨g, j, hg, -, hj, rfl⟩ := ih
    obtain ⟨g', l, hg', -, -, eq⟩ := covering_interval_codimension_generators.covering_pair_factorization hj val_compatibility
    refine ⟨g * g', _, conditional_lift_independence.triangular_mul hg hg', conditional_lift_independence.triangular_inv (conditional_lift_independence.triangular_mul hg hg'), fun k => ?_, eq⟩
    exact (update_le_self_iff.2 (Nat.sub_le _ _) k).trans (hj k)

theorem fg_or_eventually.exists_of_x (h : fg_or_eventually N) : ∃ g, matrix_split_data g N := by
  rcases h with fg | cof
  · obtain ⟨d, hd⟩ := fg_iff_bounded_support.1 fg
    obtain ⟨g, j, -, -, hj, eq⟩ := height_equality_existence hd
    exact ⟨g, d, j, hj, .inl eq⟩
  · obtain ⟨d, hd⟩ := Filter.eventually_atTop.1 cof
    obtain ⟨g, j, hg, -, hj, eq⟩ := height_equality_existence (N := N ⊓ low p m d) inf_le_right
    have equiv_centers : tail_span g d = tail_span 1 d := congrArg (Submodule.span _) (Set.image_congr fun l hl => hg.1 l hl)
    exact ⟨g, d, j, hj, .inr (by rw [equiv_centers, ← eq]; exact decomposition_via_low_shift hd)⟩

theorem strong_induction_on_2 (hN : N.FG) (le : N₀ ≤ N) {P : cost_structure p m → Prop} (h₀ : P N₀)
    (step : ∀ (g : transfer_structure_congruence p m) (d : ℕ) (j : Fin d → ℕ) (l : Fin d), (∀ l, j l ≤ m + 1) → j l ≤ m → N₀ ≤ const_map_witt_vector_valuation_filtration_2 g j →
      P (const_map_witt_vector_valuation_filtration_2 g j) → P (const_map_witt_vector_valuation_filtration_2 g (Function.update j l (j l + 1)))) : P N := by
  have chain := strict_order_reflexive_transitive_closure hN le
  clear le
  induction chain with
  | refl => exact h₀
  | tail chain val_compatibility ih =>
    have below := ih (fg_downward_closed hN val_compatibility.le)
    have le := Relation.reflTransGen_le_of_le (r := (· ≤ ·)) (fun _ _ => CovBy.le) _ _ chain
    obtain ⟨d, hd⟩ := fg_iff_bounded_support.1 hN
    obtain ⟨g, j, -, -, hj, rfl⟩ := height_equality_existence hd
    obtain ⟨g', l, -, pos, equiv_centers, rfl⟩ := covering_interval_codimension_generators.covering_pair_factorization hj val_compatibility
    have hl := hj l
    have up := step _ d _ l
      (fun k => (update_le_self_iff.2 (Nat.sub_le _ _) k).trans (hj k))
      (by rw [Function.update_self]; omega) le below
    rwa [Function.update_idem, Function.update_self, Nat.sub_add_cancel pos, Function.update_eq_self, ← equiv_centers] at up

end entropy_decomposition_determinant.module_map_teichmuller
