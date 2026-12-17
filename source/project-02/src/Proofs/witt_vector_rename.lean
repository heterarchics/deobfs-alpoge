import Proofs.flat_height_bound_proposal
import Proofs.witt_vector_rename_transfer

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound (reindex_dependency_map ev_rename_commute witt_vector_map_rename_coeff witt_vector_rename_preserves_valuation_bound)

namespace witt_rename_commute

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι ι' κ κ' : Type} {K : Type} [Field K]

abbrev witt_vector_rename_constant (n : ℕ) (f : ι → ι') : tree_node_tree_pullback_submodule (fun _ : ι => n) → tree_node_tree_pullback_submodule (fun _ : ι' => n) :=
  reindex_dependency_map (h_dep := fun _ : ι => n) (dep := fun _ : ι' => n) f fun _ => rfl

theorem witt_map_symbol_rename (f : ι → ι') (ρ₀ : MvPolynomial ι ℤ) :
    WittVector.map (rename (witt_vector_rename_constant n f) : combinatorial_structure_probabilistic_independence_bounds_2 p n ι →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] combinatorial_structure_probabilistic_independence_bounds_2 p n ι').toRingHom (symbol p n ρ₀) =
      symbol p n (rename f ρ₀) := by
  rw [symbol, symbol, eval₂_comp_left, eval₂_rename]
  congr 1
  · exact RingHom.ext_int _ _
  · funext l
    exact witt_vector_map_rename_coeff (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (h_dep := fun _ : ι => n) (dep := fun _ : ι' => n) (φ := f)
      (fun _ => rfl) l

theorem mvpoly_rename_commute (f : ι → ι') (x : MvPolynomial ι K) :
    rename (witt_vector_rename_constant n f) (map_stab p (fun _ : ι => n) K x) = map_stab p (fun _ : ι' => n) K (rename f x) := by
  have h : (rename (witt_vector_rename_constant n f)).comp (map_stab p (fun _ : ι => n) K) = (map_stab p (fun _ : ι' => n) K).comp (rename f) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, map_stab, map_stab, aeval_X, aeval_X, map_pow]
    congr 1
    have := congrArg (fun w => WittVector.coeff w 0) (witt_vector_map_rename_coeff (p := p) (K := K) (h_dep := fun _ : ι => n)
      (dep := fun _ : ι' => n) (φ := f) (fun _ => rfl) l)
    simpa [WittVector.map_coeff] using this
  exact DFunLike.congr_fun h x

theorem witt_ev_rename_commute (f : ι → ι') (g : κ → κ') (r : κ → WittVector p (combinatorial_structure_probabilistic_independence_bounds_2 p n ι)) (r' : κ' → WittVector p (combinatorial_structure_probabilistic_independence_bounds_2 p n ι'))
    (hr : ∀ i j, rename (witt_vector_rename_constant n f) ((r i).coeff j) = (r' (g i)).coeff j) (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : κ => n) :
    rename (witt_vector_rename_constant n f) (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) r Q) =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ' => n) r' (rename (witt_vector_rename_constant n g) Q) := by
  have h : (rename (witt_vector_rename_constant n f)).comp (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) r) =
      (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ' => n) r').comp (rename (witt_vector_rename_constant n g)) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ev_X_eq_phi, rename_X, ev_X_eq_phi]
    exact hr v.1.1 v.1.2
  exact DFunLike.congr_fun h Q

theorem witt_membership_rename_preserved (k : ℕ) (f : ι → ι') (g : κ → κ') (r : κ → WittVector p (combinatorial_structure_probabilistic_independence_bounds_2 p n ι))
    (r' : κ' → WittVector p (combinatorial_structure_probabilistic_independence_bounds_2 p n ι')) (hr : ∀ i j, rename (witt_vector_rename_constant n f) ((r i).coeff j) = (r' (g i)).coeff j)
    (P : combinatorial_structure_probabilistic_independence_bounds_2 p n ι) (hP : P ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k r) :
    rename (witt_vector_rename_constant n f) P ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k r' := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hP
  refine Submodule.mem_map.2 ⟨rename (witt_vector_rename_constant n g) Q, Submodule.mem_inf.2 ⟨?_, ?_⟩, (witt_ev_rename_commute f g r r' hr Q).symm⟩
  · exact bounded_height_framework.A.rename_preserves_membership_weight_bound_inductive_estimates g (fun _ => rfl) (Submodule.mem_inf.1 hQ).1
  · exact witt_vector_rename_preserves_valuation_bound (φ := g) (fun _ => rfl) (Submodule.mem_inf.1 hQ).2

theorem alg_hom_preserves_submodule_product {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B)
    {M N : Submodule K A} {M' N' : Submodule K B} (hM : ∀ x ∈ M, φ x ∈ M') (hN : ∀ x ∈ N, φ x ∈ N')
    {x : A} (hx : x ∈ M * N) : φ x ∈ M' * N' := by
  have h := Submodule.mem_map_of_mem (f := φ.toLinearMap) hx
  rw [Submodule.map_mul] at h
  exact mul_le_mul' ((Submodule.map_le_iff_le_comap (f := φ.toLinearMap)).2 fun y hy => hM y hy)
    ((Submodule.map_le_iff_le_comap (f := φ.toLinearMap)).2 fun y hy => hN y hy) h

theorem eval2_int_map_compat (ρ₀ : MvPolynomial ι ℤ) :
    eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (map (Int.castRingHom (algebraic_number_theory_minkowski.witt_vector_over_Zp p)) ρ₀) =
      symbol p n ρ₀ := by
  rw [eval₂_map, symbol]
  congr 1
  exact RingHom.ext_int _ _

end witt_rename_commute

open witt_rename_commute in
theorem opaque_instance_2 : witt_rename_commute := by
  intro p _ n k ι ι' κ κ' f g ρ ρ' u u' e τ' γ hρ hu he φ
  have hφ : φ = rename (witt_vector_rename_constant n f) := by
    have h := ev_rename_commute (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (h_dep := fun _ : ι => n) (dep := fun _ : ι' => n) (φ := f)
      (fun _ => rfl)
    exact h
  have hr : ∀ i j, rename (witt_vector_rename_constant n f) ((symbol p n (ρ i)).coeff j) = (symbol p n (ρ' (g i))).coeff j := by
    intro i j
    rw [hρ, ← witt_map_symbol_rename f (ρ i), WittVector.map_coeff]
    rfl
  have hrel : ∀ P ∈ symbol_ideal_submodule p n k ρ, φ P ∈ symbol_ideal_submodule p n k ρ' := by
    intro P hP
    rw [hφ]
    exact alg_hom_preserves_submodule_product _ (witt_membership_rename_preserved k f g _ _ hr) (fun x hx => witt_vector_rename_preserves_valuation_bound (φ := f) (fun _ => rfl) hx) hP
  refine ⟨hrel, fun x => ?_, fun D P hP => ?_, fun P hP => ?_⟩
  · rw [hφ, def_witt_coeff_power, def_witt_coeff_power, mvpoly_rename_commute, map_rename]
  · rw [hφ]
    exact witt_vector_rename_preserves_valuation_bound (φ := f) (fun _ => rfl) hP
  · rw [hφ]
    have hr' : ∀ i j, rename (witt_vector_rename_constant n f) ((eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
        (map (Int.castRingHom (algebraic_number_theory_minkowski.witt_vector_over_Zp p)) (ρ i))).coeff j) =
        (eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ι' => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
          (map (Int.castRingHom (algebraic_number_theory_minkowski.witt_vector_over_Zp p)) (ρ' (g i)))).coeff j := by
      intro i j
      rw [eval2_int_map_compat, eval2_int_map_compat]
      exact hr i j
    have hU : rename (witt_vector_rename_constant n f) (map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X u)) =
        map_stab p (fun _ : ι' => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (f u)) := by
      rw [mvpoly_rename_commute, rename_X]
    simp only [algebraic_number_theory_minkowski.Witt_null_submodule_construction, null, bot_sup_eq, sup_bot_eq, Submodule.mem_inf, Submodule.mem_iInf, hu, he,
      pow_one] at hP ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hP
    refine ⟨⟨witt_vector_rename_preserves_valuation_bound (φ := f) (fun _ => rfl) h1, witt_vector_rename_preserves_valuation_bound (φ := f) (fun _ => rfl) h2⟩, fun _ => ?_⟩
    refine alg_hom_preserves_submodule_product _ (fun x hx => ?_) (fun x hx => witt_vector_rename_preserves_valuation_bound (φ := f) (fun _ => rfl) hx) (h3 ())
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    refine Submodule.add_mem_sup ?_ (witt_membership_rename_preserved k f g _ _ hr' z hz)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [map_smul, hU]
    exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)

end bounded_height_framework.Flat
