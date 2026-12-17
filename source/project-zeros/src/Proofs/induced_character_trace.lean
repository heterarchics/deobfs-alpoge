module

public import Proofs.regular_representation_galois

@[expose] public section

namespace spectral_character_approximation.galois_trace_artin

private theorem left_invariant_function_characterization {G : Type*} [Group G] (H : Subgroup G) (f : G → ℂ) :
    f ∈ H_invariant_submodule H ↔ ∀ h ∈ H, ∀ y, f (h * y) = f y :=
  Iff.rfl

private theorem trace_of_permutation_matrix {Y : Type*} [Fintype Y] [DecidableEq Y] (σ : Y → Y) :
    LinearMap.trace ℂ (Y → ℂ) (LinearMap.funLeft ℂ ℂ σ) = ∑ y, if σ y = y then 1 else 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ Y), Matrix.trace]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    LinearMap.funLeft_apply, Pi.single_apply]

private theorem trace_restrict_eq_trace_compose_projection_galois_trace_artin {X : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (U : Submodule ℂ X) (f p : X →ₗ[ℂ] X) (hf : ∀ x ∈ U, f x ∈ U)
    (hp : ∀ x, p x ∈ U) (hpU : ∀ x ∈ U, p x = x) :
    LinearMap.trace ℂ U (f.restrict hf) = LinearMap.trace ℂ X (f ∘ₗ p) := by
  have h1 : f.restrict hf = p.codRestrict U hp ∘ₗ f ∘ₗ U.subtype :=
    LinearMap.ext fun x => Subtype.ext (by simp [hpU _ (hf x x.2)])
  have h2 : f ∘ₗ p = (f ∘ₗ U.subtype) ∘ₗ p.codRestrict U hp :=
    LinearMap.ext fun x => by simp
  rw [h1, h2, LinearMap.trace_comp_comm']

private theorem sum_indicator_subgroup_membership {G : Type*} [Group G] [DecidableEq G] (H : Subgroup G)
    [Fintype H] [DecidablePred (· ∈ H)] (c : G) :
    (∑ h : H, if (h : G) = c then (1 : ℂ) else 0) = if c ∈ H then 1 else 0 := by
  split_ifs with hc
  · rw [Finset.sum_eq_single ⟨c, hc⟩ (fun b _ hb => if_neg fun e => hb (Subtype.ext e))
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · exact Finset.sum_eq_zero fun h _ => if_neg fun (e : (h : G) = c) => hc (e ▸ h.2)


theorem character_sum_identity_via_induced_function {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (g : G) :
    restricted_trace (H_invariant_submodule H) (left_regular_representation g) = induced_function H (fun _ => 1) g := by
  classical
  have hH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hR : ∀ (u : G → ℂ) y, left_regular_representation g u y = u (y * g) := fun _ _ => rfl
  let p : (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
    (Nat.card H : ℂ)⁻¹ • ∑ h : H, LinearMap.funLeft ℂ ℂ (fun x => (h : G) * x)
  have avg_formula : ∀ (u : G → ℂ) y, p u y = (Nat.card H : ℂ)⁻¹ * ∑ h : H, u (h * y) := by
    intro u y
    simp [p, LinearMap.funLeft_apply, LinearMap.sum_apply, Finset.sum_apply]
  have hf : ∀ u ∈ H_invariant_submodule H, left_regular_representation g u ∈ H_invariant_submodule H := by
    intro u hu
    rw [left_invariant_function_characterization] at hu ⊢
    intro h hh y
    rw [hR, hR, mul_assoc]
    exact hu h hh _
  have hp : ∀ u, p u ∈ H_invariant_submodule H := by
    intro u
    rw [left_invariant_function_characterization]
    intro h' hh' y
    rw [avg_formula, avg_formula]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight (⟨h', hh'⟩ : H)) _ _ fun h => by simp [mul_assoc]
  have hpU : ∀ u ∈ H_invariant_submodule H, p u = u := by
    intro u hu
    rw [left_invariant_function_characterization] at hu
    funext y
    rw [avg_formula, Finset.sum_congr rfl fun (h : H) _ => hu h h.2 y, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Nat.card_eq_fintype_card, inv_mul_cancel_left₀ hH]
  have hcomp : left_regular_representation g ∘ₗ p =
      (Nat.card H : ℂ)⁻¹ • ∑ h : H, LinearMap.funLeft ℂ ℂ (fun x => (h : G) * (x * g)) := by
    refine LinearMap.ext fun u => funext fun y => ?_
    rw [LinearMap.comp_apply, hR, avg_formula]
    simp [LinearMap.funLeft_apply, LinearMap.sum_apply, Finset.sum_apply]
  unfold restricted_trace
  rw [dif_pos hf, trace_restrict_eq_trace_compose_projection_galois_trace_artin _ _ p hf hp hpU, hcomp, map_smul, map_sum, smul_eq_mul,
    induced_function]
  congr 1
  simp_rw [trace_of_permutation_matrix]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun x => ?_
  have hc : ∀ h : H, ((h : G) * (x * g) = x) ↔ ((h : G) = x * (x * g)⁻¹) :=
    fun h => eq_mul_inv_iff_mul_eq.symm
  have hxc : x * (x * g)⁻¹ = (x * g * x⁻¹)⁻¹ := by simp [mul_inv_rev, mul_assoc]
  simp_rw [hc, sum_indicator_subgroup_membership, hxc, H.inv_mem_iff]
  simp

end spectral_character_approximation.galois_trace_artin
