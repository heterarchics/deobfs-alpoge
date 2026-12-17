module

public import Proofs.approximation_limit_structure
import Proofs.structure_isomorphism
import Proofs.validity_preservation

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

theorem scaled_cycle {x : path_x Nat_index_type} (hx : x.filtration_data_field_galois_approximation) : ∀ᶠ a in (U : Filter ι), modular_action_structure (I a) (E a) x := by
  obtain ⟨I₀, hI⟩ := hx.1
  obtain ⟨E₀, hE⟩ := exists_energy_set hx.1
  filter_upwards [ex.names I₀, ex.levels E₀ hE.1] with a h₁ h₂
  exact ⟨hx, nonzero_eval_subtype.agree_on_subset_monotone hI h₁, hE.mono h₂ (ex.pos a)⟩

theorem valid [DecidableEq ρ] [Finite κ] {s : zeta_measure_structure Nat_index_type ρ κ} (hs : s.is_basis_x path_x.filtration_data_field_galois_approximation) :
    ∀ᶠ a in (U : Filter ι), s.is_basis_x (modular_action_structure (I a) (E a)) := by
  filter_upwards [eventually_all.2 fun i => ex.scaled_cycle (hs.1 i)] with a ha using ⟨ha, hs.2⟩

theorem rename {g : Equiv.Perm (coordinate_function_space Nat_index_type)} (hg : is_renaming_perm g) :
    ∀ᶠ a in (U : Filter ι), Renaming g (I a) := by
  obtain ⟨I₀, hI⟩ := hg
  filter_upwards [ex.names I₀] with a ha using nonzero_eval_subtype.renaming_superset hI ha

end coherent_index_data

def partial_rref_form (I : Finset Nat_index_type) (E : Finset ℝ) (f J : functional_on_states_type Nat_index_type) (ℓ : ℕ) : Prop :=
  all_properties_bundle I E f J ℓ ∧ f_additivity I E f ∧ f_of_weighted_construction_equals_sum I E f

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {J : functional_on_states_type Nat_index_type} {ℓ : ℕ}

namespace partial_rref_form
variable {I : Finset Nat_index_type} {E : Finset ℝ} {f : functional_on_states_type Nat_index_type} (h : partial_rref_form I E f J ℓ) {s : zeta_measure_structure Nat_index_type ρ κ}
  (hs : s.is_basis_x (modular_action_structure I E))
include h hs

theorem sum_beta_bound {c : ρ → κ} (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) :
    ∑ j, s.β (c j) ≤ f s := by
  have hd : ∀ j, modular_action_structure I E (s.x (c j)) := fun j => hs.1 (c j)
  rw [← h.2.2 (fun j => s.x (c j)) (fun j => s.β (c j)) hd]
  refine structure_equivalence_section_bundle_quotient.le h.1.mono (indexed_family_preserves_Q hd _) hs (e := Equiv.refl ρ) ⟨fun j i => ?_, fun _ => rfl,
    fun _ => rfl⟩
  simp [zeta_measure_structure.pi_conjugates_u, Matrix.one_apply, hc]

theorem of_stab {t : zeta_measure_structure Nat_index_type ρ' κ'} (ht : t.is_basis_x (modular_action_structure I E)) {c : ℝ}
    (e : f (t.marginalize s) = f (s.marginalize s) + c) : f t = f s + c := by
  have h₁ := h.2.1 t s ht hs
  have h₂ := h.2.1 s s hs hs
  linarith

end partial_rref_form

def ultrafilter_limit_functional (U : Ultrafilter ι) (f : ι → functional_on_states_type Nat_index_type) : functional_on_states_type Nat_index_type := fun s => ultrafilter_limit_ennreal U fun a => f a s

variable {f : ι → functional_on_states_type Nat_index_type} (h : ∀ᶠ a in (U : Filter ι), partial_rref_form (I a) (E a) (f a) J ℓ)
include h

theorem tendsto_limit_x {s : zeta_measure_structure Nat_index_type ρ κ}
    (hs : ∀ᶠ a in (U : Filter ι), s.is_basis_x (modular_action_structure (I a) (E a))) :
    Tendsto (fun a => f a s) U (𝓝 (ultrafilter_limit_functional U f s)) := by
  obtain ⟨a₀, h₀⟩ := hs.exists
  choose c hc using h₀.2
  refine tendsto_to_supremum U (C := max |∑ j, s.β (c j)| |J s|) ?_
  filter_upwards [h, hs] with a ha hsa
  exact abs_le_max_abs_abs (ha.sum_beta_bound hsa hc) (ha.1.le s hsa)

omit [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] in
theorem limit_shift_ultrafilter_limit_functionals {s : zeta_measure_structure Nat_index_type ρ κ} {t : zeta_measure_structure Nat_index_type ρ' κ'}
    (hs : ∀ᶠ a in (U : Filter ι), s.is_basis_x (modular_action_structure (I a) (E a)))
    {c : ℝ} (e : ∀ᶠ a in (U : Filter ι), f a t = f a s + c) : ultrafilter_limit_functional U f t = ultrafilter_limit_functional U f s + c :=
  ultrafilter_limit_respects_almost_le (((tendsto_limit_x h hs).add_const c).congr' (e.mono fun _ => Eq.symm))

theorem limit_monotone_ultrafilter_limit_functionals_3 {s : zeta_measure_structure Nat_index_type ρ κ} {t : zeta_measure_structure Nat_index_type ρ' κ'}
    (hs : ∀ᶠ a in (U : Filter ι), s.is_basis_x (modular_action_structure (I a) (E a)))
    (ht : ∀ᶠ a in (U : Filter ι), t.is_basis_x (modular_action_structure (I a) (E a)))
    (e : ∀ᶠ a in (U : Filter ι), f a s ≤ f a t) : ultrafilter_limit_functional U f s ≤ ultrafilter_limit_functional U f t :=
  le_of_tendsto_of_tendsto (tendsto_limit_x h hs) (tendsto_limit_x h ht) e

variable (ex : coherent_index_data U I E)
include ex

theorem limit_is_additive_ultrafilter_limit_functionals_3 : entropy_admissibility path_x.filtration_data_field_galois_approximation (ultrafilter_limit_functional U f) where
  add s s' hs hs' := by
    have v := ex.valid hs
    have v' := ex.valid hs'
    refine ultrafilter_limit_respects_almost_le (((tendsto_limit_x h v).add (tendsto_limit_x h v')).congr' ?_)
    filter_upwards [h, v, v'] with a ha h₁ h₂ using (ha.2.1 s s' h₁ h₂).symm
  diag x β hx := by
    refine ultrafilter_limit_respects_almost_le (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, eventually_all.2 fun j => ex.scaled_cycle (hx j)] with a ha hl
    exact (ha.2.2 x β hl).symm
  mono s s' p p' q hs hs' hp hp' boolean_component_weight hq := by
    refine limit_monotone_ultrafilter_limit_functionals_3 h (ex.valid hs') (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    exact ha.1.mono s s' p p' q h₁ h₂ hp hp' boolean_component_weight hq
  partial_unit_update s u s' hs hs' hb := by
    refine limit_monotone_ultrafilter_limit_functionals_3 h (ex.valid (add_preserves_property_q hs hs')) (ex.valid hb) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs', ex.valid hb] with a ha h₁ h₂ h₃
    exact ha.1.partial_unit_update s u s' h₁ h₂ h₃
  move s g hs hg := by
    refine (limit_shift_ultrafilter_limit_functionals h (ex.valid hs) (c := 0) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.rename hg] with a ha h₁ hr
    refine ha.of_stab h₁ (t := s.map_tuples (path_x.move g)) ⟨fun i => renaming_preserves_validity (h₁.1 i) hr, h₁.2⟩ ?_
    rw [add_zero]
    exact ha.1.move s s g h₁ h₁ hr
  context s I₁ I₂ x' hs hI hx' h_x_in_icc hd := by
    refine (limit_shift_ultrafilter_limit_functionals h (ex.valid hs) (c := 0) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.scaled_cycle hx', ex.names I₁, ex.names I₂] with a ha h₁ hl e₁ e₂
    refine ha.of_stab h₁ (t := s.map_tuples fun x => x.add x')
      ⟨fun i => addition_preserves_validity (h₁.1 i) hl, h₁.2⟩ ?_
    rw [add_zero]
    exact ha.1.context s s I₁ I₂ x' h₁ h₁ hI hl h_x_in_icc hd e₁ e₂
  raise s c hs := by
    refine limit_shift_ultrafilter_limit_functionals h (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs] with a ha h₁
    exact ha.of_stab h₁ (t := s.replace_coefficients_basis_system_property_preservation fun i => s.β i + c) h₁ (ha.1.raise s s c h₁ h₁)

omit h in
theorem prime_limit_transfer {P : ι → Finset ℕ}
    (prime_factors_finset_eisenstein_lattice_construction : ∀ ℓ : ℕ, ℓ.Prime → ∀ᶠ a in (U : Filter ι), ℓ ∈ P a)
    {Δ : ι → ℕ → functional_on_states_type Nat_index_type} (germ_dilation : ∀ a, ∀ ℓ ∈ P a, partial_rref_form (I a) (E a) (Δ a ℓ) J ℓ)
    (star : ∀ a, approximation_property_with_delta (I a) (E a) J (P a) (Δ a)) :
    entropy_method_data path_x.filtration_data_field_galois_approximation J fun ℓ => ultrafilter_limit_functional U fun a => Δ a ℓ := by
  have hst (ℓ : ℕ) (hℓ : ℓ.Prime) : ∀ᶠ a in (U : Filter ι), partial_rref_form (I a) (E a) (Δ a ℓ) J ℓ :=
    (prime_factors_finset_eisenstein_lattice_construction ℓ hℓ).mono fun a ha => germ_dilation a ℓ ha
  refine ⟨fun ℓ hℓ => limit_is_additive_ultrafilter_limit_functionals_3 (hst ℓ hℓ) ex, fun ℓ hℓ => ?_, fun ℓ hℓ => ?_, ?_⟩
  · intro _ _ _ _ _ _ s i hs hs'
    refine (limit_shift_ultrafilter_limit_functionals (hst ℓ hℓ) (ex.valid hs) (c := 0) ?_).trans (add_zero _)
    filter_upwards [hst ℓ hℓ, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    rw [add_zero]
    exact ha.1.prime s i h₁ h₂
  · intro _ _ _ _ _ s hs
    refine le_of_tendsto (tendsto_limit_x (hst ℓ hℓ) (ex.valid hs)) ?_
    filter_upwards [hst ℓ hℓ, ex.valid hs] with a ha h₁ using ha.1.le s h₁
  · intro _ _ _ _ _ s hs P₀ hP₀ ε hε
    beta_reduce
    have T := tendsto_finsetSum P₀ fun ℓ hℓ =>
      ((tendsto_limit_x (hst ℓ (hP₀ ℓ hℓ)) (ex.valid hs)).const_sub (J s)).const_mul (Real.log ℓ)
    obtain ⟨a, hlt, hsub, h₁⟩ := ((T.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).and
      (((eventually_all_finset P₀).2 fun ℓ hℓ => prime_factors_finset_eisenstein_lattice_construction ℓ (hP₀ ℓ hℓ)).and (ex.valid hs))).exists
    obtain ⟨sh, w, h_approx_cond_14, hw, hle⟩ := star a s h₁ (ε / 2) (half_pos hε)
    refine ⟨sh, w, h_approx_cond_14, hw, ?_⟩
    have := sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg ℓ) (sub_nonneg.2 ((germ_dilation a ℓ hℓ).1.le s h₁))
    linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.ultrafilter_limit_functionals
