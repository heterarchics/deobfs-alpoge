import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

namespace derivation_image_transfer

section Value

variable {F : Type} [Field F] (σ : F ≃+* F) (V : ValuationSubring F)

def lift_value_group_element (γ : (V.comap (σ : F →+* F)).ValueGroup) : V.ValueGroup :=
  V.valuation (σ (Function.surjInv (V.comap (σ : F →+* F)).valuation_surjective γ))

theorem lift_value_group_compatibility (f : F) : lift_value_group_element σ V ((V.comap (σ : F →+* F)).valuation f) = V.valuation (σ f) :=
  (comap_valuation_eq_iff_extended_scheme_cofinal_bounds V (σ : F →+* F) _ _).1 (Function.surjInv_eq _ _)

theorem lift_value_group_order_preserving (a b : (V.comap (σ : F →+* F)).ValueGroup) : lift_value_group_element σ V a ≤ lift_value_group_element σ V b ↔ a ≤ b := by
  obtain ⟨f, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective a
  obtain ⟨g, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective b
  rw [lift_value_group_compatibility, lift_value_group_compatibility]
  exact (comap_valuation_le_iff_extended_scheme_cofinal_bounds V (σ : F →+* F) f g).symm

theorem valuation_map_monotone_valuation_automorphism_transfer : Monotone (lift_value_group_element σ V) := fun _ _ h => (lift_value_group_order_preserving σ V _ _).2 h

theorem valuation_map_injective_valuation_automorphism_transfer {a b : (V.comap (σ : F →+* F)).ValueGroup} : lift_value_group_element σ V a = lift_value_group_element σ V b ↔ a = b := by
  simp only [le_antisymm_iff, lift_value_group_order_preserving]

theorem valuation_map_mul_valuation_automorphism_transfer (a b : (V.comap (σ : F →+* F)).ValueGroup) : lift_value_group_element σ V (a * b) = lift_value_group_element σ V a * lift_value_group_element σ V b := by
  obtain ⟨f, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective a
  obtain ⟨g, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective b
  rw [← map_mul, lift_value_group_compatibility, lift_value_group_compatibility, lift_value_group_compatibility, map_mul, map_mul]

theorem valuation_map_zero_valuation_automorphism_transfer : lift_value_group_element σ V 0 = 0 := by
  rw [← (V.comap (σ : F →+* F)).valuation.map_zero, lift_value_group_compatibility, map_zero, map_zero]

theorem valuation_map_one_valuation_automorphism_transfer : lift_value_group_element σ V 1 = 1 := by
  rw [← (V.comap (σ : F →+* F)).valuation.map_one, lift_value_group_compatibility, map_one, map_one]

theorem valuation_map_pow (a : (V.comap (σ : F →+* F)).ValueGroup) (n : ℕ) : lift_value_group_element σ V (a ^ n) = lift_value_group_element σ V a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, valuation_map_one_valuation_automorphism_transfer]
  | succ n ih => rw [pow_succ, valuation_map_mul_valuation_automorphism_transfer, ih, pow_succ]

theorem valuation_map_max (a b : (V.comap (σ : F →+* F)).ValueGroup) :
    lift_value_group_element σ V (max a b) = max (lift_value_group_element σ V a) (lift_value_group_element σ V b) :=
  (valuation_map_monotone_valuation_automorphism_transfer σ V).map_max

theorem valuation_map_finset_sup {ι : Type} (s : Finset ι) (g : ι → (V.comap (σ : F →+* F)).ValueGroup) :
    lift_value_group_element σ V (s.sup g) = s.sup fun i => lift_value_group_element σ V (g i) :=
  Finset.apply_sup_eq_sup_comp _ (valuation_map_max σ V) (by simp only [bot_eq_zero, valuation_map_zero_valuation_automorphism_transfer])

end Value

section Span

theorem semilinear_map_span_subset {R R' M M' : Type} [Semiring R] [Semiring R'] [AddCommMonoid M] [AddCommMonoid M']
    [Module R M] [Module R' M'] (f : R → R') (T : M →+ M') (hT : ∀ (c : R) m, T (c • m) = f c • T m)
    (A : Set M) : T '' (Submodule.span R A : Set M) ⊆ Submodule.span R' (T '' A) := by
  rintro _ ⟨m, hm, rfl⟩
  induction hm using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [hT]; exact Submodule.smul_mem _ _ hx

theorem semilinear_map_span_eq {R R' M M' : Type} [Semiring R] [Semiring R'] [AddCommMonoid M] [AddCommMonoid M']
    [Module R M] [Module R' M'] (f : R → R') (T : M →+ M') (hT : ∀ (c : R) m, T (c • m) = f c • T m)
    {A B : Set M} (h : Submodule.span R A = Submodule.span R B) :
    Submodule.span R' (T '' A) = Submodule.span R' (T '' B) := by
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨a, ha, rfl⟩
    exact semilinear_map_span_subset f T hT B ⟨a, h ▸ Submodule.subset_span ha, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact semilinear_map_span_subset f T hT A ⟨a, h.symm ▸ Submodule.subset_span ha, rfl⟩

end Span

section Maps

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (j : FieldIsomorphism Ω F F)

def polynomial_map_sigma (ρ : ℕ) : multiplicative_submultiplicative F ρ →+ multiplicative_submultiplicative F ρ where
  toFun g := (j.σ ∘ g.1, j.σ g.2)
  map_zero' := by ext <;> simp
  map_add' g g' := by ext <;> simp

def pair_map_sigma : F × F →+ F × F where
  toFun g := (j.σ g.1, j.σ g.2)
  map_zero' := by ext <;> simp
  map_add' g g' := by ext <;> simp

def function_map_ring_equiv (τ : Ω ≃+* Ω) (ρ : ℕ) : (Fin ρ → Ω) →+ (Fin ρ → Ω) where
  toFun v := τ ∘ v
  map_zero' := by ext; simp
  map_add' v v' := by ext; simp

def comap_valuation_subring_coe (V : ValuationSubring F) (c : V.comap (j.σ : F →+* F)) : V := ⟨j.σ c, ValuationSubring.mem_comap.1 c.2⟩

theorem polynomial_map_smul_compat {ρ : ℕ} (V : ValuationSubring F) (c : V.comap (j.σ : F →+* F)) (g : multiplicative_submultiplicative F ρ) :
    polynomial_map_sigma j ρ (c • g) = comap_valuation_subring_coe j V c • polynomial_map_sigma j ρ g := by
  ext i <;> simp [polynomial_map_sigma, comap_valuation_subring_coe, Algebra.smul_def]

theorem pair_map_smul_compat (V : ValuationSubring F) (c : V.comap (j.σ : F →+* F)) (g : F × F) :
    pair_map_sigma j (c • g) = comap_valuation_subring_coe j V c • pair_map_sigma j g := by
  ext <;> simp [pair_map_sigma, comap_valuation_subring_coe, Algebra.smul_def]

def integer_map_via_ring_equiv (τ : Ω ≃+* Ω) {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (τ a)) (c : b'.integer) : b.integer :=
  ⟨τ c, by rw [Valuation.mem_integer_iff, ← h]; exact c.2⟩

theorem integer_smul_commutes_with_map (τ : Ω ≃+* Ω) {ρ : ℕ} {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (τ a)) (c : b'.integer)
    (v : Fin ρ → Ω) : function_map_ring_equiv τ ρ (c • v) = integer_map_via_ring_equiv τ h c • function_map_ring_equiv τ ρ v := by
  ext i; simp [function_map_ring_equiv, integer_map_via_ring_equiv, Subring.smul_def]

theorem span_membership_equiv_under_automorphism (τ : Ω ≃+* Ω) {ρ : ℕ} {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (τ a))
    (A : Set (Fin ρ → Ω)) (w : Fin ρ → Ω) :
    τ ∘ w ∈ Submodule.span b.integer ((τ ∘ ·) '' A) ↔ w ∈ Submodule.span b'.integer A := by
  constructor
  · intro hw
    have h' : ∀ a, b a = b' (τ.symm a) := fun a => by rw [h, τ.apply_symm_apply]
    have := semilinear_map_span_subset (integer_map_via_ring_equiv τ.symm h') (function_map_ring_equiv τ.symm ρ) (integer_smul_commutes_with_map τ.symm h') _ ⟨τ ∘ w, hw, rfl⟩
    have e : ∀ v : Fin ρ → Ω, τ.symm ∘ (τ ∘ v) = v := fun v => by ext; simp
    simpa [function_map_ring_equiv, Set.image_image, e] using this
  · intro hw
    exact semilinear_map_span_subset (integer_map_via_ring_equiv τ h) (function_map_ring_equiv τ ρ) (integer_smul_commutes_with_map τ h) A ⟨w, hw, rfl⟩

end Maps

section sec_main

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}
  {E : Ext Ω F ρ r} {j : FieldIsomorphism Ω F F}

theorem image_set_under_automorphism_composition (d : Finset (ExtData Ω F ρ)) :
    (e_image_finset (d.image (ExtData.map_4 j)) : Set (Fin ρ → Ω)) = (j.τ ∘ ·) '' (e_image_finset d : Set (Fin ρ → Ω)) := by
  simp only [e_image_finset, Finset.coe_image, Set.image_image]; rfl

theorem projected_set_image_under_automorphism (d : Finset (ExtData Ω F ρ)) :
    (g_image_finset (d.image (ExtData.map_4 j)) : Set (multiplicative_submultiplicative F ρ)) = polynomial_map_sigma j ρ '' (g_image_finset d : Set (multiplicative_submultiplicative F ρ)) := by
  simp only [g_image_finset, Finset.coe_image, Set.image_image]; rfl

theorem membership_equiv_under_valuation_automorphism {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a)) (d : Finset (ExtData Ω F ρ)) (v : Fin ρ → Ω) :
    j.τ ∘ v ∈ bounded_degree_set b (d.image (ExtData.map_4 j)) ↔ v ∈ bounded_degree_set b' d := by
  have e : ∀ i : ExtData Ω F ρ, (ExtData.map_4 j i).c • (j.τ ∘ v) = j.τ ∘ (i.c • v) := fun i => by
    ext; simp [ExtData.map_4]
  simp only [bounded_degree_set, Set.mem_ofPred_eq, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, e, image_set_under_automorphism_composition, span_membership_equiv_under_automorphism j.τ h]

theorem eq_for_d_prime {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a)) (d : Finset (ExtData Ω F ρ)) :
    bounded_degree_set b (d.image (ExtData.map_4 j)) = (j.τ ∘ ·) '' bounded_degree_set b' d := by
  ext v
  constructor
  · intro frame_derivative_formula
    have e : j.τ ∘ (j.τ.symm ∘ v) = v := by ext; simp
    refine ⟨j.τ.symm ∘ v, (membership_equiv_under_valuation_automorphism h d _).1 (by rw [e]; exact frame_derivative_formula), e⟩
  · rintro ⟨v, frame_derivative_formula, rfl⟩
    exact (membership_equiv_under_valuation_automorphism h d v).2 frame_derivative_formula

theorem dot_product_commutes_with_fixed_automorphism (τ : Ω ≃+* Ω) {ι : Type} [Fintype ι] (κ v : ι → Ω) (hκ : ∀ i, τ (κ i) = κ i) :
    κ ⬝ᵥ (τ ∘ v) = τ (κ ⬝ᵥ v) := by
  simp [dotProduct, map_sum, map_mul, hκ]

theorem matrix_vec_mul_commutes_with_fixed_automorphism (τ : Ω ≃+* Ω) (Ξ : Matrix (Fin r) (Fin ρ) Ω) (h_stabilizer_3 : ∀ a i, τ (Ξ a i) = Ξ a i)
    (w : Fin ρ → Ω) (a : Fin r) : (Ξ *ᵥ (τ ∘ w)) a = τ ((Ξ *ᵥ w) a) := by
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul, h_stabilizer_3]

variable (j) in
theorem image_comap_relation_valuation_automorphism_transfer_2 (V : ValuationSubring F) (d : Finset (ExtData Ω F ρ)) :
    value_group_s (d.image (ExtData.map_4 j)) V = lift_value_group_element j.σ V (value_group_s d (V.comap (j.σ : F →+* F))) := by
  rw [value_group_s, value_group_s, valuation_map_finset_sup, Finset.sup_image]
  exact Finset.sup_congr rfl fun i _ => (lift_value_group_compatibility _ _ _).symm

variable (j) in
theorem image_comap_relation_valuation_automorphism_transfer_3 (V : ValuationSubring F) (d : Finset (ExtData Ω F ρ)) :
    sign_of_bool (d.image (ExtData.map_4 j)) V = lift_value_group_element j.σ V (sign_of_bool d (V.comap (j.σ : F →+* F))) := by
  rw [sign_of_bool, sign_of_bool, valuation_map_finset_sup, Finset.sup_image]
  exact Finset.sup_congr rfl fun i _ => (lift_value_group_compatibility _ _ _).symm

theorem eval_split_head_tail (hj : E.frame_branch_basis_condition L t j) (V : ValuationSubring F) :
    level_weight t E V = lift_value_group_element j.σ V (level_weight t E (V.comap (j.σ : F →+* F))) := by
  rw [level_weight, level_weight, valuation_map_pow, valuation_map_max, valuation_map_one_valuation_automorphism_transfer, lift_value_group_compatibility, j.comm, hj.base]

theorem sup_valuation_comap_relation (hj : E.frame_branch_basis_condition L t j) (V : ValuationSubring F) :
    E.l.sup V.valuation = lift_value_group_element j.σ V (E.l.sup (V.comap (j.σ : F →+* F)).valuation) := by
  rw [valuation_map_finset_sup]
  exact Finset.sup_congr rfl fun q hq => by rw [lift_value_group_compatibility, hj.l q hq]

theorem comap_relation_valuation_automorphism_transfer_3 (hj : E.frame_branch_basis_condition L t j) (V : ValuationSubring F) (i : Fin ρ) :
    E.place_product_bound V i = j.σ (E.place_product_bound (V.comap (j.σ : F →+* F)) i) := by
  simp only [Ext.place_product_bound, ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, hj.x]
  split_ifs <;> simp [hj.h]

theorem comap_transfer {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a)) {V : ValuationSubring F}
    (hV : adjoin_simple_condition b V) : adjoin_simple_condition b' (V.comap (j.σ : F →+* F)) := fun a ha => by
  rw [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, j.comm]
  exact hV _ (h a ▸ ha)

end sec_main

section phase_map_structure_matrix_quadratic_forms_3

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}
  {E : Ext Ω F ρ r} {j : FieldIsomorphism Ω F F}

theorem up_F_scalar_commutes_with_automorphism {ρ : ℕ} (a : F) (e : Fin ρ → Ω) : polynomial_map_sigma j ρ (a • up F e) = j.σ a • up F (j.τ ∘ e) := by
  ext i <;> simp [polynomial_map_sigma, up, j.comm]

theorem discriminant_preserved_under_embedding (hj : E.frame_branch_basis_condition L t j) {n : ℕ} {d : Finset (ExtData Ω F ρ)} (h : ext_is_good E n d) :
    ext_is_good E n (d.image (ExtData.map_4 j)) := by
  refine ⟨⟨?_, ?_⟩, fun V hV => ?_⟩
  · obtain ⟨i, hi, hc⟩ := h.base.1
    exact ⟨_, Finset.mem_image_of_mem _ hi, by simpa [ExtData.map_4] using hc⟩
  · rw [image_set_under_automorphism_composition, eq_top_iff]
    intro v _
    have hT : ∀ (c : Ω) (m : Fin ρ → Ω), function_map_ring_equiv j.τ ρ (c • m) = j.τ c • function_map_ring_equiv j.τ ρ m := fun c m => by
      ext; simp [function_map_ring_equiv]
    have e : function_map_ring_equiv j.τ ρ (j.τ.symm ∘ v) = v := by ext; simp [function_map_ring_equiv]
    exact semilinear_map_span_subset (fun c : Ω => j.τ c) (function_map_ring_equiv j.τ ρ) hT (e_image_finset d : Set (Fin ρ → Ω))
      ⟨j.τ.symm ∘ v, by rw [h.base.2]; trivial, e⟩
  · have hV' : ∀ a, algebraMap Ω F a ∈ V.comap (j.σ : F →+* F) := fun a => by
      rw [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, j.comm]
      exact hV _
    obtain ⟨h1, h2, h3⟩ := h.sec _ hV'
    refine ⟨?_, ?_, ?_⟩
    · rw [image_comap_relation_valuation_automorphism_transfer_2, sup_valuation_comap_relation hj, ← valuation_map_pow, ← valuation_map_pow, h1]
    · rw [image_comap_relation_valuation_automorphism_transfer_3, sup_valuation_comap_relation hj, ← valuation_map_pow, ← valuation_map_pow, h2]
    · intro i hi k
      obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hi
      have := (lift_value_group_order_preserving j.σ V _ _).2 (h3 i₀ hi₀ k)
      rw [lift_value_group_compatibility, ← image_comap_relation_valuation_automorphism_transfer_2] at this
      simpa [ExtData.map_4, comap_relation_valuation_automorphism_transfer_3 hj V k, map_sub, map_mul] using this

theorem valuation_subring_transfer_under_embedding (hj : E.frame_branch_basis_condition L t j) {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a))
    {d : Finset (ExtData Ω F ρ)} {V : ValuationSubring F} (hF : approximation_conditions_one_point_action_gl_transform t E b' d (V.comap (j.σ : F →+* F))) :
    approximation_conditions_one_point_action_gl_transform t E b (d.image (ExtData.map_4 j)) V := by
  obtain ⟨u, x, s, hu, hx, hs, hvu, hxV, ⟨p, hp, ⟨c, p₀, hp₀, rfl⟩, w, homogeneous_submodule_as_span⟩, heq⟩ := hF
  refine ⟨j.σ u, j.σ x, j.σ s, by simpa using hu, by simpa using hx, by simpa using hs, ?_,
    ValuationSubring.mem_comap.1 hxV, ⟨j.τ ∘ (c • p₀), (membership_equiv_under_valuation_automorphism h d _).2 hp,
      ⟨j.τ c, j.τ ∘ p₀, by rw [image_set_under_automorphism_composition]; exact ⟨p₀, hp₀, rfl⟩, by ext; simp⟩, j.σ ∘ w, ?_⟩, ?_⟩
  · rw [← lift_value_group_compatibility, hvu, image_comap_relation_valuation_automorphism_transfer_2]
  · rw [projected_set_image_under_automorphism, semilinear_map_span_eq (comap_valuation_subring_coe j V) (polynomial_map_sigma j ρ) (polynomial_map_smul_compat j V) homogeneous_submodule_as_span, Set.image_union, Set.image_insert_eq,
      Set.image_singleton, Set.image_image, eq_for_d_prime h d, Set.image_image]
    simp only [up_F_scalar_commutes_with_automorphism, map_div₀]
    rfl
  · have := congrArg (lift_value_group_element j.σ V) heq
    rw [valuation_map_mul_valuation_automorphism_transfer, valuation_map_mul_valuation_automorphism_transfer, valuation_map_pow, valuation_map_pow, lift_value_group_compatibility, lift_value_group_compatibility, ← eval_split_head_tail hj, ← sup_valuation_comap_relation hj, map_mul] at this
    exact this

theorem kaehler_differential_commutes_with_embedding (hj : E.frame_branch_basis_condition L t j) (g : multiplicative_submultiplicative F ρ) : valuation_subring_ring_hom_quadratic_adjoin_valuation E.κ (polynomial_map_sigma j ρ g) = pair_map_sigma j (valuation_subring_ring_hom_quadratic_adjoin_valuation E.κ g) := by
  ext <;> simp [valuation_subring_ring_hom_quadratic_adjoin_valuation, polynomial_map_sigma, pair_map_sigma, map_sum, Algebra.smul_def, j.comm, hj.κ]

theorem derivation_smc_commutes_with_embedding (hj : E.frame_branch_basis_condition L t j) (hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f)) (s f : F) :
    pair_map_sigma j (s • ratio_pair E.a E.X.D f) = j.σ s • ratio_pair E.a E.X.D (j.σ f) := by
  ext <;> simp [pair_map_sigma, ratio_pair, hj.a, hD, map_div₀]

theorem linear_independence_preserved_under_embedding_valuation_automorphism_transfer (hj : E.frame_branch_basis_condition L t j) (hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f)) {d : Finset (ExtData Ω F ρ)}
    {V : ValuationSubring F} (hL : ext_kappa_in_span E d (V.comap (j.σ : F →+* F))) : ext_kappa_in_span E (d.image (ExtData.map_4 j)) V := by
  intro i hi
  obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hi
  have h1 := semilinear_map_span_subset (comap_valuation_subring_coe j V) (pair_map_sigma j) (pair_map_smul_compat j V) _ ⟨_, hL i₀ hi₀, rfl⟩
  have e : (ExtData.map_4 j i₀).g = polynomial_map_sigma j ρ i₀.g := rfl
  rw [e, kaehler_differential_commutes_with_embedding hj]
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨ω, ⟨i', hi', i'', hi'', rfl⟩, rfl⟩
  exact ⟨_, Finset.mem_image_of_mem _ hi', _, Finset.mem_image_of_mem _ hi'', derivation_smc_commutes_with_embedding hj hD _ _⟩

theorem bounded_discriminant_transfer_under_embedding (hj : E.frame_branch_basis_condition L t j) (hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f)) {b b' : ring_hom_data L t}
    (hm : b.row_op_closed_property j.τ b') {n : ℕ} {d : Finset (ExtData Ω F ρ)} (hF : quotient_etale_pderiv_vanishing L t E n b'.1 d) :
    quotient_etale_pderiv_vanishing L t E n b.1 (d.image (ExtData.map_4 j)) := by
  have h : ∀ a, b'.1 a = b.1 (j.τ a) := hm
  refine ⟨discriminant_preserved_under_embedding hj hF.adm, fun V hV => valuation_subring_transfer_under_embedding hj h (hF.submodule_family_from_aux _ (comap_transfer h hV)),
    fun V hV => linear_independence_preserved_under_embedding_valuation_automorphism_transfer hj hD (hF.log _ (comap_transfer h hV)), ?_⟩
  obtain ⟨c, hc⟩ := hF.monic_degree_bound
  refine ⟨c, ?_⟩
  rw [eq_for_d_prime h]
  rintro _ ⟨v, frame_derivative_formula, rfl⟩
  have := hc v frame_derivative_formula
  rw [h, map_mul, map_sub, hj.base, hj.const, ← dot_product_commutes_with_fixed_automorphism j.τ _ _ hj.κ] at this
  exact this

theorem valuation_bound_preserved_under_embedding (hj : E.frame_branch_basis_condition L t j) {b b' : ring_hom_data L t} (hm : b.row_op_closed_property j.τ b') {d : Finset (ExtData Ω F ρ)}
    {z y : ℝ} (hP : ext_is_approximable E b'.1 d z y) : ext_is_approximable E b.1 (d.image (ExtData.map_4 j)) z y := by
  have h : ∀ a, b'.1 a = b.1 (j.τ a) := hm
  obtain ⟨m, m', h1, h2, h3, h4⟩ := hP
  have det_bound_divisibility : ∀ M : Matrix (Fin ρ) (Fin ρ) Ω, (M.map j.τ).det = j.τ M.det := fun M => by
    rw [RingEquiv.map_det]; rfl
  refine ⟨m.map j.τ, m'.map j.τ, ?_, fun k => ⟨(membership_equiv_under_valuation_automorphism h d _).2 (h2 k).1, fun a => ?_⟩, ?_, ?_⟩
  · rw [eq_for_d_prime h]
    rintro _ ⟨v, frame_derivative_formula, rfl⟩
    have : Set.range (m.map j.τ) = (j.τ ∘ ·) '' Set.range m := by
      ext w
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨m k, ⟨k, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, rfl⟩
    rw [this, span_membership_equiv_under_automorphism j.τ h]
    exact h1 v frame_derivative_formula
  · have e : m'.map j.τ k = j.τ ∘ m' k := rfl
    rw [e, matrix_vec_mul_commutes_with_fixed_automorphism j.τ E.Ξ hj.Ξ, ← h]
    exact (h2 k).2 a
  · rw [det_bound_divisibility]
    exact (map_ne_zero _).2 h3
  · rw [det_bound_divisibility, det_bound_divisibility, ← h, ← h]
    exact h4

end phase_map_structure_matrix_quadratic_forms_3

end derivation_image_transfer

open derivation_image_transfer in
theorem main_result_placeholder_extended_scheme_cofinal_bounds : extended_scheme_implies_derivation_image_transfer := by
  intro k L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ j hj b b' n d hm
  have hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f) := (k.form.galois_equivariance_2 Ω F E.X j hj.x).1
  exact ⟨bounded_discriminant_transfer_under_embedding hj hD hm, fun z y hP => valuation_bound_preserved_under_embedding hj hm hP⟩

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
