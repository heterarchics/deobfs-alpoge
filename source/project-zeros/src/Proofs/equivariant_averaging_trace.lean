module

public import Proofs.induced_character_orthogonality_2

@[expose] public section

namespace spectral_character_approximation

open scoped Classical

open Module

namespace equivariant_averaging

theorem trace_of_pi_type_linear_map {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (T : (ι → W) →ₗ[ℂ] ι → W) :
    LinearMap.trace ℂ (ι → W) T =
      ∑ i, LinearMap.trace ℂ W
        (LinearMap.proj i ∘ₗ T ∘ₗ LinearMap.single ℂ (fun _ : ι => W) i) := by
  have hT : T = ∑ i, LinearMap.single ℂ (fun _ : ι => W) i ∘ₗ (LinearMap.proj i ∘ₗ T) := by
    refine LinearMap.ext fun v => funext fun j => ?_
    simp [LinearMap.sum_apply, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hT]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]

theorem trace_restrict_eq_trace_compose_projection_equivariant_averaging {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (S : Submodule ℂ M) (T : M →ₗ[ℂ] M) (hT : ∀ x ∈ S, T x ∈ S)
    (P : M →ₗ[ℂ] M) (hP : ∀ x, P x ∈ S) (h_weighted_homog_sum : ∀ x ∈ S, P x = x) :
    LinearMap.trace ℂ S (T.restrict hT) = LinearMap.trace ℂ M (T ∘ₗ P) := by
  have h1 : T.restrict hT = P.codRestrict S hP ∘ₗ (T ∘ₗ S.subtype) := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    simp [h_weighted_homog_sum _ (hT x x.2)]
  rw [h1, LinearMap.trace_comp_comm']
  congr 1

theorem sum_ite_over_subgroup {G : Type*} [Group G] (H : Subgroup G) [Fintype H] (a : G)
    (F : H → ℂ) :
    (∑ h : H, if (h : G) = a then F h else 0) = if ha : a ∈ H then F ⟨a, ha⟩ else 0 := by
  split_ifs with ha
  · rw [Fintype.sum_eq_single ⟨a, ha⟩]
    · simp
    · intro h kernel_nonzero_2
      rw [if_neg]
      exact fun e => kernel_nonzero_2 (Subtype.ext e)
  · refine Finset.sum_eq_zero fun h _ => ?_
    rw [if_neg]
    rintro rfl
    exact ha h.2

theorem inverse_mul_eq_conjugation {G : Type*} [Group G] (h y g : G) :
    h⁻¹ * (y⁻¹ * g) = y⁻¹ ↔ h = y⁻¹ * g * y := by
  constructor
  · intro e
    calc h = h * y⁻¹ * y := by group
      _ = h * (h⁻¹ * (y⁻¹ * g)) * y := by rw [e]
      _ = y⁻¹ * g * y := by group
  · rintro rfl
    group

variable {G : Type*} [Group G] [Fintype G] (H : Subgroup G) {W : Type*} [AddCommGroup W]
  [Module ℂ W] (τ : Representation ℂ H W)

def equivariant_function_submodule : Submodule ℂ (G → W) where
  carrier := {f | ∀ (h : H) (x : G), f (h * x) = τ h (f x)}
  add_mem' := by
    intro f g hf hg h x
    simp [hf h x, hg h x]
  zero_mem' := by
    intro h x
    simp
  smul_mem' := by
    intro c f hf h x
    simp [hf h x]

def right_translation_linear_map (g : G) : (G → W) →ₗ[ℂ] G → W where
  toFun f x := f (x * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def averaging_projection : (G → W) →ₗ[ℂ] G → W where
  toFun f x := (Nat.card H : ℂ)⁻¹ • ∑ h : H, τ h⁻¹ (f (h * x))
  map_add' f g := by
    funext x
    simp [Finset.sum_add_distrib, smul_add]
  map_smul' c f := by
    funext x
    simp [Finset.smul_sum, smul_comm c]

theorem equivariant_submodule_mem_iff {f : G → W} :
    f ∈ equivariant_function_submodule H τ ↔ ∀ (h : H) (x : G), f (h * x) = τ h (f x) := Iff.rfl

theorem averaging_projects_into_equivariant (f : G → W) : averaging_projection H τ f ∈ equivariant_function_submodule H τ := by
  refine (equivariant_submodule_mem_iff H τ).2 fun k x => ?_
  simp only [averaging_projection, LinearMap.coe_mk, AddHom.coe_mk, map_smul, map_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight k⁻¹)]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [mul_assoc, map_mul]

theorem averaging_fixes_equivariant {f : G → W} (hf : f ∈ equivariant_function_submodule H τ) : averaging_projection H τ f = f := by
  funext x
  have hτ : ∀ h : H, τ h⁻¹ (f (h * x)) = f x := fun h => by
    rw [(equivariant_submodule_mem_iff H τ).1 hf h x, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, Module.End.one_apply]
  simp only [averaging_projection, LinearMap.coe_mk, AddHom.coe_mk, hτ, Finset.sum_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Nat.card_pos.ne'), one_smul]

theorem translation_preserves_equivariant (g : G) :
    ∀ f ∈ equivariant_function_submodule H τ, right_translation_linear_map (W := W) g f ∈ equivariant_function_submodule H τ := by
  intro f hf
  refine (equivariant_submodule_mem_iff H τ).2 fun h x => ?_
  show f (h * x * g) = τ h (f (x * g))
  rw [mul_assoc]
  exact (equivariant_submodule_mem_iff H τ).1 hf h (x * g)

noncomputable def induced_representation_on_equivariant : Representation ℂ G (equivariant_function_submodule H τ) where
  toFun g := (right_translation_linear_map (W := W) g).restrict (translation_preserves_equivariant H τ g)
  map_one' := by
    refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
    show f.1 (x * 1) = f.1 x
    rw [mul_one]
  map_mul' g₁ g₂ := by
    refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
    show f.1 (x * (g₁ * g₂)) = f.1 (x * g₁ * g₂)
    rw [mul_assoc]

theorem trace_component_of_translation_composed_with_averaging (g x : G) :
    LinearMap.proj x ∘ₗ (right_translation_linear_map g ∘ₗ averaging_projection H τ) ∘ₗ LinearMap.single ℂ (fun _ : G => W) x =
      (Nat.card H : ℂ)⁻¹ • ∑ h : H, if (h : G) * (x * g) = x then τ h⁻¹ else 0 := by
  refine LinearMap.ext fun w => ?_
  simp only [LinearMap.comp_apply, LinearMap.coe_proj, Function.eval, LinearMap.coe_single,
    LinearMap.smul_apply, LinearMap.sum_apply]
  show (Nat.card H : ℂ)⁻¹ • ∑ h : H, τ h⁻¹ ((Pi.single x w : G → W) (h * (x * g))) = _
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Pi.single_apply]
  split_ifs <;> simp

theorem character_of_induced_eq_character_of_tau [FiniteDimensional ℂ W] (g : G) :
    (induced_representation_on_equivariant H τ).character g = induced_function H τ.character g := by
  show LinearMap.trace ℂ _ ((right_translation_linear_map (W := W) g).restrict (translation_preserves_equivariant H τ g)) = _
  rw [trace_restrict_eq_trace_compose_projection_equivariant_averaging _ _ _ (averaging_projection H τ) (averaging_projects_into_equivariant H τ)
    (fun f hf => averaging_fixes_equivariant H τ hf), trace_of_pi_type_linear_map]
  simp only [trace_component_of_translation_composed_with_averaging, map_smul, map_sum, apply_ite (LinearMap.trace ℂ W), map_zero,
    smul_eq_mul]
  rw [induced_function, ← Finset.mul_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.inv G)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (Equiv.inv H)]
  simp only [Equiv.inv_apply, inv_inv, Subgroup.coe_inv, inverse_mul_eq_conjugation]
  exact sum_ite_over_subgroup H _ (fun h => τ.character h)

theorem invariant_function_is_right_G_invariant {f : equivariant_function_submodule H τ} (hf : f ∈ (induced_representation_on_equivariant H τ).invariants)
    (x g : G) : f.1 (x * g) = f.1 x := by
  have := congrArg (fun u : equivariant_function_submodule H τ => u.1 x) ((Representation.mem_invariants _ f).1 hf g)
  exact this

noncomputable def invariants_linear_equiv_equivariant_averaging : (induced_representation_on_equivariant H τ).invariants ≃ₗ[ℂ] τ.invariants where
  toFun f := ⟨f.1.1 1, (Representation.mem_invariants _ _).2 fun h => by
    rw [← (equivariant_submodule_mem_iff H τ).1 f.1.2 h 1, mul_one]
    simpa using invariant_function_is_right_G_invariant H τ f.2 1 h⟩
  invFun w := ⟨⟨fun _ => w.1, (equivariant_submodule_mem_iff H τ).2 fun h _ =>
      ((Representation.mem_invariants _ _).1 w.2 h).symm⟩,
    (Representation.mem_invariants _ _).2 fun _ => rfl⟩
  left_inv f := Subtype.ext (Subtype.ext (funext fun x => by
    show f.1.1 1 = f.1.1 x
    simpa using (invariant_function_is_right_G_invariant H τ f.2 1 x).symm))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end equivariant_averaging

theorem induction_preserves_invariant_subspace_dimensions : induction_preserves_invariants := by
  intro G _ _ H W _ _ _ τ
  exact ⟨equivariant_averaging.equivariant_function_submodule H τ, inferInstance, inferInstance, inferInstance,
    equivariant_averaging.induced_representation_on_equivariant H τ, equivariant_averaging.character_of_induced_eq_character_of_tau H τ,
    LinearEquiv.finrank_eq (equivariant_averaging.invariants_linear_equiv_equivariant_averaging H τ)⟩

end spectral_character_approximation
