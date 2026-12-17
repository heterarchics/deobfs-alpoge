module
public import Proofs.basis_repr_zmod_quotient
public import Proofs.crt_decomposition_fibers

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {σ : Type} [Fintype σ] [DecidableEq σ]
  {m : ℕ}

def field_approximation_property [NeZero m] (f : O → ZMod m) (τ : ℝ) (E : σ → saturation_set → ZMod m) (V : σ → saturation_set → O) : Prop :=
  proper_analytic_action_data (fun o α => E α o) ∧ ∀ α, probability_x (fun o => E α o ≠ f (V α o)) ≤ τ

namespace punctured_function_decoding

theorem measurable_map_cone {Γ Δ : Type} {Y : saturation_set → Δ} {Z : saturation_set → Γ} (f : Γ → Δ) (h : ∀ ω, Y ω = f (Z ω)) :
    measurable_wrt Y Z :=
  fun ω ω' hz => by rw [h ω, h ω', hz]

abbrev composite_structure (D : Type) (j₀ : D) (n : ℕ) : Type := {j // j ≠ j₀} → ZMod n

def split (j₀ : D) (n : ℕ) : uniform_ball D n ≃ ZMod n × composite_structure D j₀ n where
  toFun x := (x j₀, fun j => x j.1)
  invFun p j := if h : j = j₀ then p.1 else p.2 ⟨j, h⟩
  left_inv x := by
    funext j
    by_cases h : j = j₀
    · subst h
      simp
    · simp [h]
  right_inv p := by
    refine Prod.ext (by simp) (funext fun j => ?_)
    simp [j.2]

def pi_equiv_of_pi_equiv {Γ Δ Λ : σ → Type} (e : ∀ α, Γ α × Δ α ≃ Λ α) :
    ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Λ α) where
  toFun p α := e α (p.1 α, p.2 α)
  invFun y := (fun α => ((e α).symm (y α)).1, fun α => ((e α).symm (y α)).2)
  left_inv p := by
    refine Prod.ext (funext fun α => ?_) (funext fun α => ?_) <;> simp
  right_inv y := by
    funext α
    simp

def punctured_basis_evaluation (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) {n : ℕ} (r : composite_structure D j₀ n) : ZMod m :=
  ρ (∑ j : {j // j ≠ j₀}, ((r j).val : ℤ) • b j.1)

def reconstruct_punctured_function (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ)
    (p : ZMod m × (Fin (n / m) × composite_structure D j₀ n)) : uniform_ball D n :=
  (split j₀ n).symm ((((u⁻¹ * (p.1 - punctured_basis_evaluation b ρ j₀ p.2.2) : ZMod m).val + m * (p.2.1 : ℕ) : ℕ) : ZMod n), p.2.2)

theorem zmod_lift_bound [NeZero m] {n : ℕ} (a : ZMod m) (k : Fin (n / m)) : a.val + m * (k : ℕ) < n := by
  have h1 : a.val < m := ZMod.val_lt a
  have h2 : (k : ℕ) + 1 ≤ n / m := k.2
  calc a.val + m * (k : ℕ) < m + m * (k : ℕ) := by omega
    _ = m * ((k : ℕ) + 1) := by ring
    _ ≤ m * (n / m) := Nat.mul_le_mul_left _ h2
    _ ≤ n := Nat.mul_div_le n m

theorem decode_val_formula [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ)
    (p : ZMod m × (Fin (n / m) × composite_structure D j₀ n)) :
    (reconstruct_punctured_function b ρ j₀ u n p j₀).val = (u⁻¹ * (p.1 - punctured_basis_evaluation b ρ j₀ p.2.2) : ZMod m).val + m * (p.2.1 : ℕ) := by
  simp only [reconstruct_punctured_function, split, Equiv.coe_fn_symm_mk, dite_true]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (zmod_lift_bound _ _)]

theorem decode_at_non_j0 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ)
    (p : ZMod m × (Fin (n / m) × composite_structure D j₀ n)) (j : {j // j ≠ j₀}) : reconstruct_punctured_function b ρ j₀ u n p j.1 = p.2.2 j := by
  simp [reconstruct_punctured_function, split, j.2]

theorem decode_injective [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ)
    (n : ℕ) : Function.Injective (reconstruct_punctured_function b ρ j₀ u n) := by
  rintro ⟨e, k, r⟩ ⟨e', k', r'⟩ h
  have hr : r = r' := funext fun j => by
    have h1 := decode_at_non_j0 b ρ j₀ u n (e, k, r) j
    have h2 := decode_at_non_j0 b ρ j₀ u n (e', k', r') j
    rw [h] at h1
    exact h1.symm.trans h2
  subst hr
  have boolean_component_weight := congrArg (fun x : uniform_ball D n => (x j₀).val) h
  simp only [decode_val_formula] at boolean_component_weight
  set a := (u⁻¹ * (e - punctured_basis_evaluation b ρ j₀ r) : ZMod m)
  set a' := (u⁻¹ * (e' - punctured_basis_evaluation b ρ j₀ r) : ZMod m)
  have hm : 0 < m := NeZero.pos m
  have ha : a.val = a'.val := by
    have := congrArg (· % m) boolean_component_weight
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
    exact this
  have hk : (k : ℕ) = k' := by
    have := congrArg (· / m) boolean_component_weight
    simp only [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
    exact this
  have ha' : a = a' := ZMod.val_injective m ha
  have he : e = e' := by
    have := congrArg (fun x => (u : ZMod m) * x) ha'
    simp only [a, a', ← mul_assoc, Units.mul_inv, one_mul] at this
    exact sub_left_injective this
  rw [he, Fin.ext hk]

theorem encode_decode_roundtrip_rho [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ)
    (hu : ρ (b j₀) = u) (n : ℕ) (p : ZMod m × (Fin (n / m) × composite_structure D j₀ n)) :
    ρ (inv_apply_2 b (reconstruct_punctured_function b ρ j₀ u n p)) = p.1 := by
  have hs : ∑ j : {j // j ≠ j₀}, (((reconstruct_punctured_function b ρ j₀ u n p) j.1).val : ℤ) • b j.1 =
      ∑ j : {j // j ≠ j₀}, ((p.2.2 j).val : ℤ) • b j.1 :=
    Finset.sum_congr rfl fun j _ => by rw [decode_at_non_j0]
  unfold inv_apply_2
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j₀, hs, map_add, decode_val_formula, map_zsmul, hu, zsmul_eq_mul]
  change _ + punctured_basis_evaluation b ρ j₀ p.2.2 = _
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, mul_comm, ← mul_assoc, Units.mul_inv,
    one_mul, sub_add_cancel]

theorem decode_surjective_characterization [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) {n : ℕ}
    [NeZero n] (x : uniform_ball D n) (a : ZMod m) (k : Fin (n / m))
    (h : ((x j₀).val : ℤ) = (a.val : ℤ) + (m : ℤ) * ((k : ℕ) : ℤ)) :
    x = reconstruct_punctured_function b ρ j₀ u n ((u : ZMod m) * a + punctured_basis_evaluation b ρ j₀ (fun j => x j.1), k, fun j => x j.1) := by
  have h' : (x j₀).val = a.val + m * (k : ℕ) := by exact_mod_cast h
  apply (split j₀ n).injective
  refine Prod.ext ?_ (funext fun j => ?_)
  · simp only [reconstruct_punctured_function, Equiv.apply_symm_apply, add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
    change x j₀ = _
    rw [← h', ZMod.natCast_zmod_val]
  · simp only [reconstruct_punctured_function, Equiv.apply_symm_apply]
    rfl

def decode_equiv (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ) :
    (ZMod m × Fin (n / m)) × composite_structure D j₀ n ≃ ZMod m × (Fin (n / m) × composite_structure D j₀ n) where
  toFun p := ((u : ZMod m) * p.1.1 + punctured_basis_evaluation b ρ j₀ p.2, (p.1.2, p.2))
  invFun y := (((u⁻¹ : (ZMod m)ˣ) * (y.1 - punctured_basis_evaluation b ρ j₀ y.2.2), y.2.1), y.2.2)
  left_inv p := by
    obtain ⟨⟨a, k⟩, r⟩ := p
    simp [← mul_assoc]
  right_inv y := by
    obtain ⟨e, k, r⟩ := y
    simp [← mul_assoc]

end punctured_function_decoding

open punctured_function_decoding in
theorem main_construction_field_valuation_galois [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → saturation_set → uniform_ball D (q α)}
    (hX : proper_analytic_action_data fun o α => X α o) {Δ : Type} {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    (hXZ : Indep (fun o α => X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (Θ : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (E : σ → saturation_set → ZMod m) (Q : (α : σ) → saturation_set → Θ α) (dec : (α : σ) → ZMod m × Θ α → uniform_ball D (q α)),
      (∀ α, Function.Injective (dec α)) ∧ (∀ α e θ, ρ (inv_apply_2 b (dec α (e, θ))) = e) ∧
        proper_analytic_action_data (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, probability_x (fun o => X α o ≠ dec α (E α o, Q α o)) ≤ (m : ℝ) / q α := by
  obtain ⟨j₀, sieve_bound_2⟩ := hρ
  set u := sieve_bound_2.unit
  have hu : ρ (b j₀) = (u : ZMod m) := sieve_bound_2.unit_spec.symm
  let φ := (pi_equiv_of_pi_equiv fun α => (split j₀ (q α)).symm).symm
  let standard_etale_charts : saturation_set → ((α : σ) → uniform_ball D (q α)) := fun o α => X α o
  let x_finite_product : saturation_set → ((α : σ) → ZMod (q α)) := fun o α => X α o j₀
  let filtration_structure_valuation_eval_degree_root_set : saturation_set → ((α : σ) → composite_structure D j₀ (q α)) := fun o α j => X α o j.1
  have hφ : ∀ o, φ (standard_etale_charts o) = (x_finite_product o, filtration_structure_valuation_eval_degree_root_set o) := fun o => rfl
  have h_lift_preserves_pair : proper_analytic_action_data (pair_height_add x_finite_product filtration_structure_valuation_eval_degree_root_set) := equiv_preserves_valid_config hX φ
  obtain ⟨fractal_witness, h_subset_closure, tower_height_le_j⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_lift_preserves_pair
  have indep_shifted_pair_10 : Indep (pair_height_add x_finite_product filtration_structure_valuation_eval_degree_root_set) Z :=
    hXZ.mono (measurable_map_cone (fun x => φ x) fun o => (hφ o).symm) (Z_independent_of_itself Z)
  have h1 : Indep Z (pair_height_add filtration_structure_valuation_eval_degree_root_set x_finite_product) :=
    (indep_shifted_pair_10.mono (measurable_map_cone (fun p => (p.2, p.1)) fun _ => rfl) (Z_independent_of_itself Z)).symm
  have indep_shifted_pair_12 : Indep x_finite_product (pair_height_add Z filtration_structure_valuation_eval_degree_root_set) := (Indep.shift_associativity h1 tower_height_le_j.symm).1.symm
  have nonvanishing_jac : Loc (pair_height_add Z filtration_structure_valuation_eval_degree_root_set) := loc_pair_fst_snd one_point_weighted_sum_probabilistic_independence_bounds h_subset_closure.1 Prod.mk
  obtain ⟨E', Q', h_adjoin_le_q, hind, hpr⟩ := field_ext_pigeonhole_decoding fractal_witness nonvanishing_jac indep_shifted_pair_12 hm
  let convergence_of_scaled_sums : saturation_set → ((α : σ) → ZMod m × Fin (q α / m)) := fun o α => (E' α o, Q' α o)
  let T : saturation_set → ((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m) × ((α : σ) → Fin (q α / m)) :=
    fun o => ((fun α => x_finite_product o α), (fun α => E' α o), (fun α => Q' α o))
  have h_indep_convergence : Indep convergence_of_scaled_sums filtration_structure_valuation_eval_degree_root_set :=
    hind.mono (measurable_map_cone (fun t α => (t.2.1 α, t.2.2 α)) fun _ => rfl) (Z_satisfies_property_with_shift Z filtration_structure_valuation_eval_degree_root_set)
  have h_analytic_action_data : proper_analytic_action_data (pair_height_add convergence_of_scaled_sums filtration_structure_valuation_eval_degree_root_set) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_adjoin_le_q, h_subset_closure, h_indep_convergence⟩
  have hTR : Indep (pair_height_add T filtration_structure_valuation_eval_degree_root_set) Z := by
    have h2 : Indep T (pair_height_add filtration_structure_valuation_eval_degree_root_set Z) :=
      hind.mono (Z_independent_of_itself T) (measurable_map_cone (fun p => (p.2, p.1)) fun _ => rfl)
    have h3 : Indep filtration_structure_valuation_eval_degree_root_set Z :=
      hXZ.mono (measurable_map_cone (fun x α j => x α j.1) fun _ => rfl) (Z_independent_of_itself Z)
    exact (Indep.shift_associativity h2 h3).1
  let ψ := pi_equiv_of_pi_equiv fun α => decode_equiv b ρ j₀ u (q α)
  refine ⟨fun α => Fin (q α / m) × composite_structure D j₀ (q α), fun α => inferInstance, fun α => inferInstance,
    fun α => ⟨(⟨0, Nat.div_pos (hm α) (NeZero.pos m)⟩, 0)⟩,
    fun α o => (u : ZMod m) * E' α o + punctured_basis_evaluation b ρ j₀ (filtration_structure_valuation_eval_degree_root_set o α), fun α o => (Q' α o, filtration_structure_valuation_eval_degree_root_set o α),
    fun α => reconstruct_punctured_function b ρ j₀ u (q α), fun α => decode_injective b ρ j₀ u (q α),
    fun α e θ => encode_decode_roundtrip_rho b ρ j₀ u hu (q α) (e, θ), ?_, ?_, fun α => ?_⟩
  · exact equiv_preserves_valid_config h_analytic_action_data ψ
  · refine hTR.mono (measurable_map_cone (fun p => (φ.symm (p.1.1, p.2),
      fun α => (u : ZMod m) * p.1.2.1 α + punctured_basis_evaluation b ρ j₀ (p.2 α), fun α => (p.1.2.2 α, p.2 α))) fun o => ?_)
      (Z_independent_of_itself Z)
    refine Prod.ext ?_ rfl
    exact (φ.symm_apply_apply (standard_etale_charts o)).symm
  · refine le_trans (density_monotone_equidistribution_zeta_properties_3 fun o kernel_nonzero => ?_) (hpr α)
    intro hB
    exact kernel_nonzero (decode_surjective_characterization b ρ j₀ u (X α o) (E' α o) (Q' α o) hB)

end additive_combinatorics_sieve.Field
