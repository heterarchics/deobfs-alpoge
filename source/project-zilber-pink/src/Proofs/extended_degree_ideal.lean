module
public import Proofs.quotient_module_scalar_action
public import Proofs.zmod_approximation_lift
public import Proofs.basis_unit_mod_powers

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace extended_degree_and_measurable_pairs
open quotient_recursive_approximation
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

def implies_next (equivariance_data : ℕ) : Fin G.n ⊕ Fin 1 → ℕ := Sum.elim (fun k => G.modulus_exponent_shifted k) (fun _ => equivariance_data)

instance extended_degree_ne_zero (equivariance_data : ℕ) [NeZero equivariance_data] (α : Fin G.n ⊕ Fin 1) : NeZero (implies_next G equivariance_data α) := by
  rcases α with k | _
  · exact G.field_intermediate_ne_zero k
  · exact (inferInstance : NeZero equivariance_data)

def cone_target_map {equivariance_data : ℕ} (T : saturation_set → uniform_ball D equivariance_data) : (α : Fin G.n ⊕ Fin 1) → saturation_set → uniform_ball D (implies_next G equivariance_data α)
  | Sum.inl k => G.X k
  | Sum.inr _ => T

def extended_ideal_generator {equivariance_data : ℕ} (T : saturation_set → uniform_ball D equivariance_data) (j : ℕ) : saturation_set → 𝓞 L :=
  if j < G.n then fun ω => inv_apply_2 b (G.X j ω) else fun ω => inv_apply_2 b (T ω)

def degree_pair_to_function_add_hom (equivariance_data : ℕ) : ((k : Fin G.n) → uniform_ball D (G.modulus_exponent_shifted k)) × uniform_ball D equivariance_data →+
    ((α : Fin G.n ⊕ Fin 1) → uniform_ball D (implies_next G equivariance_data α)) where
  toFun p α := match α with
    | Sum.inl k => p.1 k
    | Sum.inr _ => p.2
  map_zero' := by funext α; rcases α with k | _ <;> rfl
  map_add' x y := by funext α; rcases α with k | _ <;> rfl

theorem degree_pair_to_function_surjective (equivariance_data : ℕ) : Function.Surjective (degree_pair_to_function_add_hom G equivariance_data) := by
  intro f
  refine ⟨(fun k => f (Sum.inl k), f (Sum.inr 0)), ?_⟩
  funext α
  rcases α with k | i
  · rfl
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

theorem measurable_pair_of_transform {equivariance_data : ℕ} [NeZero equivariance_data] (T : saturation_set → uniform_ball D equivariance_data)
    (hT : proper_analytic_action_data fun ω => ((fun k : Fin G.n => G.X k ω), T ω)) :
    proper_analytic_action_data fun ω α => cone_target_map G T α ω := by
  have h := proper_analytic_action_data.comp hT (surjective_add_hom_is_measurable (degree_pair_to_function_add_hom G equivariance_data) (degree_pair_to_function_surjective G equivariance_data))
  have e : (fun ω α => cone_target_map G T α ω) = (degree_pair_to_function_add_hom G equivariance_data) ∘ (fun ω => ((fun k : Fin G.n => G.X k ω), T ω)) := by
    funext ω α
    rcases α with k | _ <;> rfl
  rw [e]
  exact h

def proj_to_X_B0 : ((k : Fin G.n) → uniform_ball D (G.modulus_exponent_shifted k)) × uniform_ball D G.B₀ × uniform_ball D G.has_sesquilinear_decomposition × (Fin G.N → uniform_ball D G.has_sesquilinear_decomposition × uniform_ball D G.B₀) →+
    ((k : Fin G.n) → uniform_ball D (G.modulus_exponent_shifted k)) × uniform_ball D G.B₀ where
  toFun p := (p.1, p.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

def proj_to_X : ((k : Fin G.n) → uniform_ball D (G.modulus_exponent_shifted k)) × uniform_ball D G.B₀ × uniform_ball D G.has_sesquilinear_decomposition × (Fin G.N → uniform_ball D G.has_sesquilinear_decomposition × uniform_ball D G.B₀) →+
    ((k : Fin G.n) → uniform_ball D (G.modulus_exponent_shifted k)) × uniform_ball D G.has_sesquilinear_decomposition where
  toFun p := (p.1, p.2.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem measurable_pair_X_Z : proper_analytic_action_data fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω) :=
  proper_analytic_action_data.comp G.equiv_extension_preserves_injectivity (surjective_add_hom_is_measurable (proj_to_X_B0 G) (by rintro ⟨x, z⟩; exact ⟨(x, z, 0, 0), rfl⟩))

theorem measurable_pair_X_R : proper_analytic_action_data fun ω => ((fun k : Fin G.n => G.X k ω), G.R ω) :=
  proper_analytic_action_data.comp G.equiv_extension_preserves_injectivity (surjective_add_hom_is_measurable (proj_to_X G) (by rintro ⟨x, z⟩; exact ⟨(x, 0, z, 0), rfl⟩))

theorem B0_le_product_log_bounds (k : ℕ) : G.B₀ ≤ G.modulus_exponent_shifted k := Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)

theorem existence_of_F_with_bound {equivariance_data : ℕ} [NeZero equivariance_data] (T : saturation_set → uniform_ball D equivariance_data)
    (hT : proper_analytic_action_data fun ω => ((fun k : Fin G.n => G.X k ω), T ω)) (m : ℕ) [NeZero m] (h_abs_m_bound : m ≤ G.B₀)
    (h_m_ne_zero_2 : m ≤ equivariance_data) :
    ∃ F : saturation_set → (Fin (G.n + 1) → uniform_ball D m), proper_analytic_action_data F ∧ ∀ j : Fin (G.n + 1),
      probability_x (fun ω => F ω j ≠ basis_repr_to_zmod b m (extended_ideal_generator G T j ω)) ≤
        if (j : ℕ) < G.n then (Fintype.card D : ℝ) * m / G.B₀ else (Fintype.card D : ℝ) * m / equivariance_data := by
  have hX := measurable_pair_of_transform G T hT
  have hm : ∀ α, m ≤ implies_next G equivariance_data α := by
    rintro (k | _)
    · exact le_trans h_abs_m_bound (B0_le_product_log_bounds G k)
    · exact h_m_ne_zero_2
  obtain ⟨F', Q, hu, -, he⟩ := multi_basis_approximation_mod_m (fun _ => b) hX (modular_update_probability.loc_const ()) (modular_update_probability.loc_implies_indep_trivial hX.1) hm
  beta_reduce at he
  let e : ((α : Fin G.n ⊕ Fin 1) → uniform_ball D m × (D → Fin (implies_next G equivariance_data α / m))) ≃
      ((Fin G.n ⊕ Fin 1) → uniform_ball D m) × ((α : Fin G.n ⊕ Fin 1) → (D → Fin (implies_next G equivariance_data α / m))) :=
    { toFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      invFun := fun p α => (p.1 α, p.2 α)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hF' : proper_analytic_action_data fun o α => F' α o :=
    independent_family_measure.joint_valid_implies_component_valid (E' := fun o α => Q α o) (independent_family_measure.equiv_preserves_valid_config hu e)
  have infimum_related_value : ∀ α, probability_x (fun o => F' α o ≠ basis_repr_to_zmod b m (inv_apply_2 b (cone_target_map G T α o))) ≤
      Fintype.card D * (m : ℝ) / implies_next G equivariance_data α := by
    intro α
    refine le_trans (modular_update_probability.density_monotone_equidistribution_zeta_properties_3 ?_) (he α)
    intro o kernel_nonzero heq
    apply kernel_nonzero
    rw [heq, encode_additive, quotient_map_mul_m_is_zero, add_zero, coeff_reduction_divisor]
  refine ⟨fun ω j => F' (finSumFinEquiv.symm j) ω,
    independent_family_measure.equiv_preserves_valid_config hF' (Equiv.arrowCongr finSumFinEquiv (Equiv.refl _)), ?_⟩
  rintro ⟨j, hj⟩
  simp only [Fin.val_mk]
  by_cases hjn : j < G.n
  · have hs : finSumFinEquiv.symm (⟨j, hj⟩ : Fin (G.n + 1)) = Sum.inl ⟨j, hjn⟩ :=
      finSumFinEquiv_symm_apply_castAdd (⟨j, hjn⟩ : Fin G.n)
    have hl : extended_ideal_generator G T j = fun ω => inv_apply_2 b (cone_target_map G T (Sum.inl ⟨j, hjn⟩) ω) := by
      unfold extended_ideal_generator
      rw [ite_eq_left hjn]
      rfl
    rw [ite_eq_left hjn, hs, hl]
    refine le_trans (infimum_related_value _) (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast G.prime_bound_positive) ?_)
    exact_mod_cast B0_le_product_log_bounds G j
  · obtain rfl : j = G.n := by omega
    have hs : finSumFinEquiv.symm (⟨G.n, hj⟩ : Fin (G.n + 1)) = Sum.inr 0 :=
      finSumFinEquiv_symm_apply_natAdd (0 : Fin 1)
    have hl : extended_ideal_generator G T G.n = fun ω => inv_apply_2 b (cone_target_map G T (Sum.inr 0) ω) := by
      unfold extended_ideal_generator
      rw [ite_eq_right (lt_irrefl _)]
      rfl
    rw [ite_eq_right (lt_irrefl _), hs, hl]
    exact infimum_related_value _

theorem sum_if_lt_eq (n : ℕ) (A B : ℝ) :
    ∑ j : Fin (n + 1), (if (j : ℕ) < n then A else B) = n * A + B := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.val_last]

end extended_degree_and_measurable_pairs
end additive_combinatorics_sieve.Field
