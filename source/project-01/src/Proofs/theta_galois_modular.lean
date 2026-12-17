import Proofs.symmetric_form_smul
import Proofs.galois_span_decomposition
import Proofs.bounded_height_complex

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : abelian_variety_data g k C Γ}
  {F F' F'' G G' : V (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

namespace abelian_variety_data

private theorem is_theta_compatible.add (h : X.is_theta_compatible F) (h' : X.is_theta_compatible G) : X.is_theta_compatible (F + G) :=
  ⟨h.1.add h'.1, fun l hl => funext fun a => by
    have e := congrFun (h.2 l hl) a
    have e' := congrFun (h'.2 l hl) a
    simp only [ring_automorphism_lifting.K.sqrt_eight_lambda_eta, Pi.add_apply] at e e' ⊢
    rw [mul_add, e, e']⟩

private theorem galois_theta_compatibility.add (h : X.galois_theta_compatibility σ F F') (h' : X.galois_theta_compatibility σ G G') :
    X.galois_theta_compatibility σ (F + G) (F' + G') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.add_apply, Pi.add_apply, map_add, h n a a' h₀ h₁ h₂, h' n a a' h₀ h₁ h₂]

private theorem galois_theta_compatibility.smul (h : X.galois_theta_compatibility σ F F') (c : ℂ) :
    X.galois_theta_compatibility σ (c • F) (σ.1 c • F') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, h n a a' h₀ h₁ h₂]

private theorem galois_theta_compatibility.symm (h : X.galois_theta_compatibility σ F F') : X.galois_theta_compatibility σ⁻¹ F' F :=
  fun n a' a h₀ h₁ h₂ => by
    have e₁ : X.map (n ^ 2 • a) = 0 := by rw [map_nsmul, ← h₂, ← map_nsmul, ← map_nsmul, h₁, map_zero]
    have e₂ : X.action σ (X.map a) = X.map a' := by
      rw [← h₂, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [← h n a a' h₀ e₁ e₂]
    exact σ.1.symm_apply_apply _

private theorem is_theta_compatible.ext (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.is_theta_compatible F) (h' : X.is_theta_compatible G)
    (e : ∀ x, X.map (M • x) = 0 → F x = G x) : F = G := by
  have z := vanishing_from_theta_galois_modular (h.add (h'.smul (-1))).modular_form_even_weight M₀ (by rwa [mul_one]) fun x hx => by
    simp [e x hx]
  rwa [neg_one_smul, add_neg_eq_zero] at z

private theorem galois_theta_compatibility.unique_2 (h : X.galois_theta_compatibility σ F F') (h' : X.galois_theta_compatibility σ F F'')
    (t : X.is_theta_compatible F') (t' : X.is_theta_compatible F'') : F' = F'' := by
  have M₀ : 16 * k * k ≠ 0 := by simp [X.ne_zero]
  refine t.ext M₀ dvd_rfl t' fun x hx => ?_
  obtain ⟨y, -, e⟩ := equivariant_lift_on_kernel σ M₀ hx
  rw [e _ _ h, e _ _ h']

variable (X) in
def galois_stable_submodule : Submodule ℂ (V (Fin g) → ℂ) where
  carrier := {F | X.is_theta_compatible F ∧ ∀ σ : Γ, ∃ F', X.is_theta_compatible F' ∧ X.galois_theta_compatibility σ F F'}
  add_mem' := fun ⟨t, h⟩ ⟨t', h'⟩ => ⟨t.add t', fun σ =>
    let ⟨_, u, v⟩ := h σ
    let ⟨_, u', v'⟩ := h' σ
    ⟨_, u.add u', v.add v'⟩⟩
  zero_mem' := by
    have t : X.is_theta_compatible 0 := ⟨by simpa using X.symm_implies.c_prime_is_valid.smul 0, fun l _ => funext fun a => by simp [sqrt_eight_lambda_eta]⟩
    exact ⟨t, fun σ => ⟨0, t, fun _ _ _ _ _ _ => by simp⟩⟩
  smul_mem' := fun c _ ⟨t, h⟩ => ⟨t.smul c, fun σ =>
    let ⟨_, u, v⟩ := h σ
    ⟨_, u.smul _, v.smul c⟩⟩

theorem galois_action_on_submodule (σ : Γ) (w : X.galois_stable_submodule) :
    ∃ w' : X.galois_stable_submodule, X.galois_theta_compatibility σ w.1 w'.1 := by
  obtain ⟨F, t, h⟩ := w.2.2 σ
  refine ⟨⟨F, t, fun τ => ?_⟩, h⟩
  obtain ⟨G, u, v⟩ := w.2.2 (τ * σ)
  exact ⟨G, u, by simpa using h.symm.trans v⟩

theorem galois_representative_exists : ∃ a : Γ → X.galois_stable_submodule →+ X.galois_stable_submodule, (∀ σ w, X.galois_theta_compatibility σ w.1 (a σ w).1) ∧
    (∀ σ τ w, a (σ * τ) w = a σ (a τ w)) ∧ ∀ σ (c : ℂ) w, a σ (c • w) = σ.1 c • a σ w := by
  choose a ha using galois_action_on_submodule (X := X)
  have u : ∀ σ (w w' : X.galois_stable_submodule), X.galois_theta_compatibility σ w.1 w'.1 → a σ w = w' := fun σ w w' h =>
    Subtype.ext ((ha σ w).unique_2 h (a σ w).2.1 w'.2.1)
  exact ⟨fun σ => AddMonoidHom.mk' (a σ) fun w w' => u _ _ _ ((ha σ w).add (ha σ w')), ha,
    fun σ τ w => u _ _ _ ((ha τ w).trans (ha σ _)), fun σ c w => u _ _ _ ((ha σ w).smul c)⟩

private theorem algebraic_theta_values.alt_preserves_relation (M₀ : M ≠ 0) (h : X.algebraic_theta_values M B F) (e : X.galois_theta_compatibility σ F F') :
    X.algebraic_theta_values M B F' where
  instance_construction_discriminant_height_main n x n₀ hx := by
    obtain ⟨y, hy, e'⟩ := equivariant_lift_on_kernel σ n₀ hx
    rw [e' _ _ e]
    exact (h.instance_construction_discriminant_height_main n y n₀ hy).algHom σ.1.toRingHom.toRatAlgHom
  low x hx := by
    obtain ⟨y, hy, e'⟩ := equivariant_lift_on_kernel σ M₀ hx
    rw [e' _ _ e]
    exact (h.low y hy).map _

end abelian_variety_data

theorem abelian_variety_data.bounded_family_existence (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.bounded_orbit_point M B ω) {c : ℂ} (c₀ : c ≠ 0)
    (low : ∀ b, X.algebraic_theta_values M B (c • X.sigma_eval_def b))
    (fixed : ∀ b (σ : Γ), σ.1 ω = ω → ∀ x, X.map (M • x) = 0 → σ.1 (c * X.sigma_eval_def b x) = c * X.sigma_eval_def b x) :
    ∃ m ≤ (16 * k) ^ (2 * g) * B, ∃ ψ : Fin m → V (Fin g) → ℂ, X.theta_span_condition_theta_galois_modular ψ ∧
      ∀ i, X.algebraic_theta_values M (height_bound_formula_matrix_quadratic_forms_4 B B) (ψ i) := by
  obtain ⟨r, hr, s, hs⟩ := galois_module_span_decomposition h.orbit
  obtain ⟨a, ha, mul, lin⟩ := galois_representative_exists (X := X)
  let w : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k) → X.galois_stable_submodule := fun b =>
    c • ⟨X.sigma_eval_def b, satisfies_predicate b, fun σ => equivariant_predicate_existence σ b⟩
  have hw : ∀ b (σ : Γ), σ.1 ω = ω → a σ (w b) = w b := fun b σ e =>
    Subtype.ext ((a σ (w b)).2.1.ext M₀ hM (w b).2.1 fun x hx =>
      ((ha σ (w b)).equivariance_under_fixed_points M₀ (h.fixed σ e) hx).trans (fixed b σ e x hx))
  let φ : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k) × Fin r → X.galois_stable_submodule := fun p =>
    ∑ j, (s j).1 ω ^ (p.2 : ℕ) • a (s j) (w p.1)
  let e := (Fintype.equivFin (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k) × Fin r)).symm
  have lw : ∀ b j, X.algebraic_theta_values M B (a (s j) (w b)).1 := fun b j => (low b).alt_preserves_relation M₀ (ha (s j) (w b))
  have val : ∀ p x, (φ p).1 x = ∑ j, (s j).1 ω ^ (p.2 : ℕ) * (a (s j) (w p.1)).1 x := fun p x => by
    simp [φ]
  refine ⟨_, ?_, fun i => (φ (e i)).1, ⟨fun i => (φ (e i)).2.1, fun σ i => ?_, fun b => ?_⟩,
    fun i => ⟨fun n x n₀ hx => ?_, fun x hx => ?_⟩⟩
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    rw [← pow_add, ← two_mul]
    exact Nat.mul_le_mul_left _ hr
  · have k₁ := ha σ (φ (e i))
    rwa [show a σ (φ (e i)) = φ (e i) from (hs _ a mul lin _ (hw _)).1 _ σ] at k₁
  · have k₁ := Submodule.mem_map_of_mem (f := X.galois_stable_submodule.subtype) (hs _ a mul lin _ (hw b)).2
    rw [Submodule.map_span] at k₁
    have k₂ : X.sigma_eval_def b = c⁻¹ • X.galois_stable_submodule.subtype (w b) := (inv_smul_smul₀ c₀ _).symm
    rw [k₂]
    refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ k₁)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨e.symm (b, i), by simp only [Equiv.apply_symm_apply]; rfl⟩
  · beta_reduce
    rw [val]
    exact Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((h.low.map _).extension_is_algebraic.pow _).mul ((lw _ j).instance_construction_discriminant_height_main n x n₀ hx)
  · beta_reduce
    rw [val]
    exact bounded_height_and_action_data.trace hr ((e i).2.2.le.trans hr) (fun j => h.low.map _) fun j => (lw _ j).low x hx

end matrix_quadratic_forms_2
