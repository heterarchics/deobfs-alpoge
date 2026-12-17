module

public import Proofs.ultrafilter_limit_entropy
import Proofs.structure_equivalence_bundle
import Proofs.renaming_fiber_properties

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.ultrafilter_limit_functionals
open section_bundle_quotient

variable {ι ρ κ ρ' κ' : Type} {U : Ultrafilter ι} {I : ι → Finset Nat_index_type} {E : ι → Finset ℝ}

variable (U I E) in
structure coherent_index_data : Prop where
  names : ∀ I₀, ∀ᶠ a in (U : Filter ι), I₀ ⊆ I a
  levels : ∀ E₀ : Finset ℝ, (∀ e ∈ E₀, 0 < e) → ∀ᶠ a in (U : Filter ι), E₀ ⊆ E a
  pos : ∀ a, ∀ e ∈ E a, 0 < e

namespace coherent_index_data
variable (ex : coherent_index_data U I E)
include ex

theorem ring_component_def {x : path_x Nat_index_type} (hx : x.chain_of_boxes) : ∀ᶠ a in (U : Filter ι), modular_action_structure (I a) (E a) x := by
  obtain ⟨I₀, hI⟩ := hx.1
  obtain ⟨E₀, hE⟩ := exists_finset_witness hx.1
  filter_upwards [ex.names I₀, ex.levels E₀ hE.1] with a h₁ h₂
  exact ⟨hx, theta_non_degenerate.congruence_mono_index_renaming_agreement hI h₁, hE.mono h₂ (ex.pos a)⟩

theorem valid [DecidableEq ρ] [Finite κ] {s : zeta_function_structure Nat_index_type ρ κ} (hs : s.valid_basis_conditions path_x.chain_of_boxes) :
    ∀ᶠ a in (U : Filter ι), s.valid_basis_conditions (modular_action_structure (I a) (E a)) :=
  (eventually_all.2 fun i => ex.ring_component_def (hs.1 i)).mono fun _ h => ⟨h, hs.2⟩

theorem rename {g : Equiv.Perm (coordinate_function_space Nat_index_type)} (hg : is_renaming_perm g) : ∀ᶠ a in (U : Filter ι), Renaming g (I a) :=
  hg.elim fun I₀ h => (ex.names I₀).mono fun _ => theta_non_degenerate.renaming_subset_extension h

end coherent_index_data

def partial_rref_form (I : Finset Nat_index_type) (E : Finset ℝ) (f J : functional_on_states_type Nat_index_type) (ℓ : ℕ) : Prop :=
  all_properties_bundle I E f J ℓ ∧ additivity_of_f_on_disjoint_structures I E f ∧ f_of_weighted_construction_equals_sum I E f

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {J : functional_on_states_type Nat_index_type} {ℓ : ℕ}

namespace partial_rref_form
variable {I : Finset Nat_index_type} {E : Finset ℝ} {f : functional_on_states_type Nat_index_type} (h : partial_rref_form I E f J ℓ) {s : zeta_function_structure Nat_index_type ρ κ}
  (hs : s.valid_basis_conditions (modular_action_structure I E))
include h hs

theorem norm_finset_sum_le_padic_norm_bounds_and_embeddings {c : ρ → κ} (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  have edge_point : structure_equivalence_section_bundle_quotient (zeta_function_structure.const_map_witt_vector_valuation_filtration_2 (fun j => s.x (c j)) fun j => s.β (c j)) s (Equiv.refl ρ) c :=
    ⟨fun j i => (Matrix.one_apply (α := ℤ)).trans (hc i j).symm, fun _ => rfl, fun _ => rfl⟩
  exact (h.2.2 _ _ fun j => hs.1 (c j)).ge.trans (edge_point.le h.1.mono (satisfies_of_family (fun _ => hs.1 _) _) hs)

theorem relation_descend {t : zeta_function_structure Nat_index_type ρ' κ'} (ht : t.valid_basis_conditions (modular_action_structure I E)) {c : ℝ} (e : f (t.finsum_x s) = f (s.finsum_x s) + c) :
    f t = f s + c := by
  have e₁ : f (t.finsum_x s) = f t + f s := h.2.1 t s ht hs
  have e₂ : f (s.finsum_x s) = f s + f s := h.2.1 s s hs hs
  linarith

end partial_rref_form

def ultrafilter_limit_functional (U : Ultrafilter ι) (f : ι → functional_on_states_type Nat_index_type) : functional_on_states_type Nat_index_type := fun s => ultrafilter_limit_ennreal U fun a => f a s

variable {f : ι → functional_on_states_type Nat_index_type} (h : ∀ᶠ a in (U : Filter ι), partial_rref_form (I a) (E a) (f a) J ℓ)
include h

theorem ultrafilter_limit_tendsto_ultrafilter_limit_functionals {s : zeta_function_structure Nat_index_type ρ κ} (hs : ∀ᶠ a in (U : Filter ι), s.valid_basis_conditions (modular_action_structure (I a) (E a))) :
    Tendsto (fun a => f a s) U (𝓝 (ultrafilter_limit_functional U f s)) := by
  obtain ⟨_, h₀⟩ := hs.exists
  choose c hc using h₀.2
  refine ultrafilter_limit_tendsto_ultrafilter_limit_completeness U (C := max |∑ j, s.β (c j)| |J s|) ?_
  filter_upwards [h, hs] with a ha boolean_component_weight
  exact abs_le_max_abs_abs (ha.norm_finset_sum_le_padic_norm_bounds_and_embeddings boolean_component_weight hc) (ha.1.le s boolean_component_weight)

omit [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] in
theorem limit_shift_additive {s : zeta_function_structure Nat_index_type ρ κ} {t : zeta_function_structure Nat_index_type ρ' κ'} (hs : ∀ᶠ a in (U : Filter ι), s.valid_basis_conditions (modular_action_structure (I a) (E a)))
    {c : ℝ} (e : ∀ᶠ a in (U : Filter ι), f a t = f a s + c) : ultrafilter_limit_functional U f t = ultrafilter_limit_functional U f s + c :=
  ultrafilter_val_eq_of_equiv (((ultrafilter_limit_tendsto_ultrafilter_limit_functionals h hs).add_const c).congr' (e.mono fun _ => Eq.symm))

theorem limit_monotone_ultrafilter_limit_functionals_2 {s : zeta_function_structure Nat_index_type ρ κ} {t : zeta_function_structure Nat_index_type ρ' κ'} (hs : ∀ᶠ a in (U : Filter ι), s.valid_basis_conditions (modular_action_structure (I a) (E a)))
    (ht : ∀ᶠ a in (U : Filter ι), t.valid_basis_conditions (modular_action_structure (I a) (E a))) (e : ∀ᶠ a in (U : Filter ι), f a s ≤ f a t) :
    ultrafilter_limit_functional U f s ≤ ultrafilter_limit_functional U f t :=
  le_of_tendsto_of_tendsto (ultrafilter_limit_tendsto_ultrafilter_limit_functionals h hs) (ultrafilter_limit_tendsto_ultrafilter_limit_functionals h ht) e

variable (ex : coherent_index_data U I E)
include ex

theorem limit_is_additive_ultrafilter_limit_functionals_2 : entropy_admissibility path_x.chain_of_boxes (ultrafilter_limit_functional U f) where
  add s s' hs hs' := by
    refine ultrafilter_val_eq_of_equiv (((ultrafilter_limit_tendsto_ultrafilter_limit_functionals h (ex.valid hs)).add (ultrafilter_limit_tendsto_ultrafilter_limit_functionals h (ex.valid hs'))).congr' ?_)
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha boolean_component_weight hv'
    exact (ha.2.1 s s' boolean_component_weight hv').symm
  diag x β hx := by
    refine ultrafilter_val_eq_of_equiv (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, ex.valid (satisfies_of_family hx β)] with a ha boolean_component_weight
    exact (ha.2.2 x β boolean_component_weight.1).symm
  mono s s' p p' q hs hs' e e' boolean_component_weight hq := by
    refine limit_monotone_ultrafilter_limit_functionals_2 h (ex.valid hs') (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    exact ha.1.mono s s' p p' q h₁ h₂ e e' boolean_component_weight hq
  triangular_map s u s' hs hs' hu := by
    refine limit_monotone_ultrafilter_limit_functionals_2 h (ex.valid (valid_closed_under_join hs hs')) (ex.valid hu) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs', ex.valid hu] with a ha h₁ h₂ h₃
    exact ha.1.triangular_map s u s' h₁ h₂ h₃
  move s g hs hg := by
    refine (limit_shift_additive h (ex.valid hs) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.rename hg] with a ha boolean_component_weight multi_poly_index_map
    exact ha.relation_descend (t := s.map_tuples (path_x.move g)) boolean_component_weight ⟨fun i => renaming_preserves_membership (boolean_component_weight.1 i) multi_poly_index_map, boolean_component_weight.2⟩
      ((ha.1.move s s g boolean_component_weight boolean_component_weight multi_poly_index_map).trans (add_zero _).symm)
  context s I₁ I₂ x' hs on hx' h_valid_index hd := by
    refine (limit_shift_additive h (ex.valid hs) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.ring_component_def hx', ex.names I₁, ex.names I₂] with a ha boolean_component_weight loc h₁ h₂
    exact ha.relation_descend (t := s.map_tuples fun x => x.add x') boolean_component_weight ⟨fun i => renaming_preserves_addition (boolean_component_weight.1 i) loc, boolean_component_weight.2⟩
      ((ha.1.context s s I₁ I₂ x' boolean_component_weight boolean_component_weight on loc h_valid_index hd h₁ h₂).trans (add_zero _).symm)
  raise s c hs := by
    refine limit_shift_additive h (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs] with a ha boolean_component_weight
    exact ha.relation_descend (t := s.replace_coefficients_basis_system_property_preservation fun i => s.β i + c) boolean_component_weight boolean_component_weight (ha.1.raise s s c boolean_component_weight boolean_component_weight)

theorem limit_invariant_under_update [DecidableEq κ] {s : zeta_function_structure Nat_index_type ρ κ} {i : κ} (hs : s.valid_basis_conditions path_x.chain_of_boxes)
    (hi : (s.column_update i ℓ 1).valid_basis_conditions path_x.chain_of_boxes) : ultrafilter_limit_functional U f (s.column_update i ℓ 1) = ultrafilter_limit_functional U f s := by
  refine (limit_shift_additive h (ex.valid hs) ?_).trans (add_zero _)
  filter_upwards [h, ex.valid hs, ex.valid hi] with a ha h₁ h₂
  exact (ha.1.prime s i h₁ h₂).trans (add_zero _).symm

theorem limit_bounded_by_J {s : zeta_function_structure Nat_index_type ρ κ} (hs : s.valid_basis_conditions path_x.chain_of_boxes) : ultrafilter_limit_functional U f s ≤ J s := by
  refine le_of_tendsto (ultrafilter_limit_tendsto_ultrafilter_limit_functionals h (ex.valid hs)) ?_
  filter_upwards [h, ex.valid hs] with a ha boolean_component_weight
  exact ha.1.le s boolean_component_weight

omit h in
theorem prime_indexed_limit_validity {P : ι → Finset ℕ} (prime_count_in_range : ∀ ℓ : ℕ, ℓ.Prime → ∀ᶠ a in (U : Filter ι), ℓ ∈ P a)
    {Δ : ι → ℕ → functional_on_states_type Nat_index_type} (module_morphism_id : ∀ a, ∀ ℓ ∈ P a, partial_rref_form (I a) (E a) (Δ a ℓ) J ℓ)
    (star : ∀ a, approximation_property_with_delta (I a) (E a) J (P a) (Δ a)) :
    entropy_method_data path_x.chain_of_boxes J fun ℓ => ultrafilter_limit_functional U fun a => Δ a ℓ :=
  have h : ∀ {ℓ : ℕ}, ℓ.Prime → ∀ᶠ a in (U : Filter ι), partial_rref_form (I a) (E a) (Δ a ℓ) J ℓ :=
    fun hℓ => (prime_count_in_range _ hℓ).mono fun a => module_morphism_id a _
  { f_is_additive := fun _ hℓ => limit_is_additive_ultrafilter_limit_functionals_2 (h hℓ) ex
    prime := fun _ hℓ _ _ _ _ _ _ _ _ hs hi => limit_invariant_under_update (h hℓ) ex hs hi
    le := fun _ hℓ _ _ _ _ _ _ hs => limit_bounded_by_J (h hℓ) ex hs
    star := fun s hs P₀ hP ε hε => by
      have lim : Tendsto (fun a => ∑ ℓ ∈ P₀, Real.log ℓ * (J s - Δ a ℓ s)) U
          (𝓝 (∑ ℓ ∈ P₀, Real.log ℓ * (J s - ultrafilter_limit_functional U (fun a => Δ a ℓ) s))) :=
        tendsto_finsetSum _ fun ℓ hℓ => ((ultrafilter_limit_tendsto_ultrafilter_limit_functionals (h (hP ℓ hℓ)) (ex.valid hs)).const_sub _).const_mul _
      have sub : ∀ᶠ a in (U : Filter ι), ∀ ℓ ∈ P₀, ℓ ∈ P a :=
        (eventually_all_finset P₀).2 fun ℓ hℓ => prime_count_in_range ℓ (hP ℓ hℓ)
      obtain ⟨a, of_target, boolean_component_weight, hsub⟩ :=
        ((lim.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).and ((ex.valid hs).and sub)).exists
      obtain ⟨sh, w, share, existence_of_encoding_with_bounds, threshold_power⟩ := star a s boolean_component_weight (ε / 2) (half_pos hε)
      have more : ∑ ℓ ∈ P₀, Real.log ℓ * (J s - Δ a ℓ s) ≤ ∑ ℓ ∈ P a, Real.log ℓ * (J s - Δ a ℓ s) :=
        sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ =>
          mul_nonneg (Real.log_natCast_nonneg ℓ) (sub_nonneg.2 ((module_morphism_id a ℓ hℓ).1.le s boolean_component_weight))
      exact ⟨sh, w, share, existence_of_encoding_with_bounds, by linarith⟩ }

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.ultrafilter_limit_functionals
