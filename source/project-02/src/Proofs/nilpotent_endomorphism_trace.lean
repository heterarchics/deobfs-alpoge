import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

namespace finite_dim_range_nilpotent_trace

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

private def has_finite_dimensional_range (x : Module.End k V) : Prop := FiniteDimensional k (LinearMap.range x)

private theorem has_finite_dimensional_range.le_mul_left_mono {x y : Module.End k V} (hy : has_finite_dimensional_range y) : has_finite_dimensional_range (x * y) := by
  unfold has_finite_dimensional_range at *
  rw [Module.End.mul_eq_comp, LinearMap.range_comp]
  infer_instance

private theorem has_finite_dimensional_range.le_mul_right_mono {x y : Module.End k V} (hx : has_finite_dimensional_range x) : has_finite_dimensional_range (x * y) := by
  unfold has_finite_dimensional_range at *
  rw [Module.End.mul_eq_comp]
  exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range y x)

private theorem has_finite_dimensional_range.add {x y : Module.End k V} (hx : has_finite_dimensional_range x) (hy : has_finite_dimensional_range y) :
    has_finite_dimensional_range (x + y) := by
  unfold has_finite_dimensional_range at *
  exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le x y)

private theorem has_finite_dimensional_range.neg_mem_2 {x : Module.End k V} (hx : has_finite_dimensional_range x) : has_finite_dimensional_range (-x) := by
  unfold has_finite_dimensional_range at *
  rw [LinearMap.range_neg]
  exact hx

private theorem has_finite_dimensional_range.sub_2 {x y : Module.End k V} (hx : has_finite_dimensional_range x) (hy : has_finite_dimensional_range y) :
    has_finite_dimensional_range (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg_mem_2

private theorem nilpotent_composition_with_range_kernel {A W : Submodule k V} [FiniteDimensional k W] {z f q : Module.End k V}
    (hz : ∀ a ∈ A, z a = 0) (hq : ∀ v, q v ∈ A) (hf : ∀ a ∈ A, f a ∈ A ⊔ W) :
    has_finite_dimensional_range (z * f * q) := by
  unfold has_finite_dimensional_range
  apply Submodule.finiteDimensional_of_le (S₂ := W.map z)
  rintro _ ⟨v, rfl⟩
  obtain ⟨a, ha, w, hw, h⟩ := Submodule.mem_sup.1 (hf _ (hq v))
  refine ⟨w, hw, ?_⟩
  simp only [Module.End.mul_apply]
  rw [← h, map_add, hz a ha, zero_add]

private theorem trace_eq_restrict_trace (hT : invariant_submodule_trace_decomposition) {x : Module.End k V} (W : Submodule k V)
    [FiniteDimensional k W] (hx : LinearMap.range x ≤ W) :
    stable_trace x = LinearMap.trace k W
      (x.restrict (p := W) (q := W) (fun v _ => hx (LinearMap.mem_range_self x v))) :=
  (hT k V x W 1 (fun v _ => hx (LinearMap.mem_range_self x v)) inferInstance
    (fun v => by rw [pow_one]; exact hx (LinearMap.mem_range_self x v))).2

private theorem trace_add_nilpotent (hT : invariant_submodule_trace_decomposition) {x y : Module.End k V} (hx : has_finite_dimensional_range x) (hy : has_finite_dimensional_range y) :
    stable_trace (x + y) = stable_trace x + stable_trace y := by
  unfold has_finite_dimensional_range at hx hy
  have hxy : LinearMap.range (x + y) ≤ LinearMap.range x ⊔ LinearMap.range y :=
    LinearMap.range_add_le x y
  rw [trace_eq_restrict_trace hT _ hxy, trace_eq_restrict_trace hT (LinearMap.range x ⊔ LinearMap.range y) le_sup_left,
    trace_eq_restrict_trace hT (LinearMap.range x ⊔ LinearMap.range y) le_sup_right, ← map_add]
  rfl

private theorem trace_neg_nilpotent (hT : invariant_submodule_trace_decomposition) {x : Module.End k V} (hx : has_finite_dimensional_range x) :
    stable_trace (-x) = -stable_trace x := by
  unfold has_finite_dimensional_range at hx
  have hn : LinearMap.range (-x) ≤ LinearMap.range x := by rw [LinearMap.range_neg]
  rw [trace_eq_restrict_trace hT _ hn, trace_eq_restrict_trace hT (LinearMap.range x) le_rfl, ← map_neg]
  rfl

private theorem trace_sub_nilpotent (hT : invariant_submodule_trace_decomposition) {x y : Module.End k V} (hx : has_finite_dimensional_range x) (hy : has_finite_dimensional_range y) :
    stable_trace (x - y) = stable_trace x - stable_trace y := by
  rw [sub_eq_add_neg, trace_add_nilpotent hT hx hy.neg_mem_2, trace_neg_nilpotent hT hy, ← sub_eq_add_neg]

private theorem trace_mul_commute_nilpotent (hT : invariant_submodule_trace_decomposition) {x y : Module.End k V} (hy : has_finite_dimensional_range y) :
    stable_trace (x * y) = stable_trace (y * x) := by
  unfold has_finite_dimensional_range at hy
  have h1 : LinearMap.range (x * y) ≤ LinearMap.range y ⊔ (LinearMap.range y).map x := by
    rw [Module.End.mul_eq_comp, LinearMap.range_comp]
    exact le_sup_right
  have h2 : LinearMap.range (y * x) ≤ LinearMap.range y := by
    rw [Module.End.mul_eq_comp]
    exact LinearMap.range_comp_le_range _ _
  rw [trace_eq_restrict_trace hT _ h1, trace_eq_restrict_trace hT _ h2]
  let Y : ↥(LinearMap.range y ⊔ (LinearMap.range y).map x) →ₗ[k] ↥(LinearMap.range y) :=
    (y.domRestrict _).codRestrict _ (fun v => LinearMap.mem_range_self y v)
  let X : ↥(LinearMap.range y) →ₗ[k] ↥(LinearMap.range y ⊔ (LinearMap.range y).map x) :=
    (x.domRestrict _).codRestrict _ (fun v => Submodule.mem_sup_right (Submodule.mem_map_of_mem v.2))
  have e1 : (x * y).restrict (p := LinearMap.range y ⊔ (LinearMap.range y).map x)
      (q := LinearMap.range y ⊔ (LinearMap.range y).map x)
      (fun v _ => h1 (LinearMap.mem_range_self (x * y) v)) = X ∘ₗ Y := rfl
  have e2 : (y * x).restrict (p := LinearMap.range y) (q := LinearMap.range y)
      (fun v _ => h2 (LinearMap.mem_range_self (y * x) v)) = Y ∘ₗ X := rfl
  rw [e1, e2, LinearMap.trace_comp_comm']

private theorem commutator_nilpotent_trace_zero (hT : invariant_submodule_trace_decomposition) {x y : Module.End k V}
    (h : has_finite_dimensional_range x ∨ has_finite_dimensional_range y) :
    has_finite_dimensional_range (x * y - y * x) ∧ stable_trace (x * y - y * x) = 0 := by
  rcases h with hx | hy
  · refine ⟨hx.le_mul_right_mono.sub_2 hx.le_mul_left_mono, ?_⟩
    rw [trace_sub_nilpotent hT hx.le_mul_right_mono hx.le_mul_left_mono, trace_mul_commute_nilpotent hT (x := y) hx, sub_self]
  · refine ⟨hy.le_mul_left_mono.sub_2 hy.le_mul_right_mono, ?_⟩
    rw [trace_sub_nilpotent hT hy.le_mul_left_mono hy.le_mul_right_mono, trace_mul_commute_nilpotent hT hy, sub_self]

private theorem trace_factor_through_projection (hT : invariant_submodule_trace_decomposition) {A : Submodule k V} {p φ : Module.End k V}
    (hpid : ∀ v ∈ A, p v = v) (hφA : ∀ v, φ v ∈ A) (hr : has_finite_dimensional_range (φ * p)) :
    eventually_finite_rank_endomorphism φ ∧ stable_trace φ = stable_trace (φ * p) := by
  unfold has_finite_dimensional_range at hr
  have h_val_bound_15 : ∀ u ∈ LinearMap.range (φ * p), u ∈ A := by
    rintro _ ⟨v, rfl⟩
    exact hφA _
  have h_has_good_limit_5 : ∀ u ∈ LinearMap.range (φ * p), φ u ∈ LinearMap.range (φ * p) := fun u hu =>
    ⟨u, by rw [Module.End.mul_apply, hpid u (h_val_bound_15 u hu)]⟩
  have house_pow_le_pow_house : ∀ v, (φ ^ 2) v ∈ LinearMap.range (φ * p) := fun v =>
    ⟨φ v, by rw [pow_two, Module.End.mul_apply, Module.End.mul_apply, hpid _ (hφA v)]⟩
  obtain ⟨h1, h2⟩ := hT k V φ _ 2 h_has_good_limit_5 hr house_pow_le_pow_house
  refine ⟨h1, h2.trans ?_⟩
  rw [trace_eq_restrict_trace hT (LinearMap.range (φ * p)) le_rfl]
  congr 1
  ext u
  simp only [LinearMap.restrict_apply, Module.End.mul_apply, hpid _ (h_val_bound_15 _ u.2)]

private theorem is_compl_modular_lattice {A B X D : Submodule k V} (hX : IsCompl (A ⊓ B) X)
    (hD : IsCompl (A ⊔ B) D) : IsCompl A (B ⊓ X ⊔ D) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxA hxK
    obtain ⟨b, hb, d, hd, rfl⟩ := Submodule.mem_sup.1 hxK
    have mem_sup_2 : d ∈ A ⊔ B := by
      have : d = (b + d) - b := by abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hxA) (Submodule.mem_sup_right hb.1)
    have moller_character_formula : d = 0 := Submodule.disjoint_def.1 hD.disjoint d mem_sup_2 hd
    subst moller_character_formula
    rw [add_zero] at hxA ⊢
    exact Submodule.disjoint_def.1 hX.disjoint b ⟨hxA, hb.1⟩ hb.2
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have frame_derivative_formula : v ∈ A ⊔ B ⊔ D := by rw [hD.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y, hy, d, hd, rfl⟩ := Submodule.mem_sup.1 frame_derivative_formula
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    have hb' : b ∈ A ⊓ B ⊔ X := by rw [hX.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨c, hc, x, hx, rfl⟩ := Submodule.mem_sup.1 hb'
    have hxB : x ∈ B := by
      have : x = (c + x) - c := by abel
      rw [this]
      exact Submodule.sub_mem _ hb hc.2
    have : a + (c + x) + d = (a + c) + (x + d) := by abel
    rw [this]
    exact Submodule.add_mem_sup (Submodule.add_mem _ ha hc.1)
      (Submodule.add_mem_sup ⟨hxB, hx⟩ hd)

private theorem exists_idempotent_decomposition_finite_dim_range_nilpotent_trace (A B : Submodule k V) [FiniteDimensional k ↥(A ⊓ B)]
    [FiniteDimensional k (V ⧸ (A ⊔ B))] :
    ∃ e t : Module.End k V, (∀ v, e v ∈ A) ∧ (∀ v ∈ A, e v = v) ∧ (∀ v, t v ∈ B) ∧
      (∀ v ∈ B, t v = v) ∧ has_finite_dimensional_range (e + t - 1) := by
  obtain ⟨X, hX⟩ := Submodule.exists_isCompl (A ⊓ B)
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (A ⊔ B)
  have hA : IsCompl A (B ⊓ X ⊔ D) := is_compl_modular_lattice hX hD
  have hB : IsCompl B (A ⊓ X ⊔ D) :=
    is_compl_modular_lattice (by rwa [inf_comm]) (by rwa [sup_comm])
  have : FiniteDimensional k D :=
    LinearEquiv.finiteDimensional (Submodule.quotientEquivOfIsCompl _ _ hD)
  refine ⟨Submodule.projection A _ hA, Submodule.projection B _ hB,
    Submodule.projection_apply_mem hA, fun v frame_derivative_formula => Submodule.projection_apply_left hA ⟨v, frame_derivative_formula⟩,
    Submodule.projection_apply_mem hB, fun v frame_derivative_formula => Submodule.projection_apply_left hB ⟨v, frame_derivative_formula⟩, ?_⟩
  unfold has_finite_dimensional_range
  apply Submodule.finiteDimensional_of_le (S₂ := A ⊓ B ⊔ D)
  rintro _ ⟨v, rfl⟩
  have frame_derivative_formula := Submodule.projection_add_projection_eq_self hA v
  have hK := Submodule.projection_apply_mem hA.symm v
  have ha := Submodule.projection_apply_mem hA v
  obtain ⟨b, hb, d, hd, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := Submodule.mem_sup.1 hK
  have ha' : Submodule.projection A _ hA v ∈ A ⊓ B ⊔ X := by
    rw [hX.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨c, hc, x, hx, hcx⟩ := Submodule.mem_sup.1 ha'
  have hxA : x ∈ A := by
    have : x = Submodule.projection A _ hA v - c := by rw [← hcx]; abel
    rw [this]
    exact Submodule.sub_mem _ ha hc.1
  have hvs : v = c + x + (b + d) := by rw [hcx, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, frame_derivative_formula]
  have htc : Submodule.projection B _ hB c = c := Submodule.projection_apply_left hB ⟨c, hc.2⟩
  have htx : Submodule.projection B _ hB x = 0 :=
    (Submodule.projection_apply_eq_zero_iff hB).2 (Submodule.mem_sup_left ⟨hxA, hx⟩)
  have product_valuation_bound_relation_valuation_construction : Submodule.projection B _ hB b = b := Submodule.projection_apply_left hB ⟨b, hb.1⟩
  have htd : Submodule.projection B _ hB d = 0 :=
    (Submodule.projection_apply_eq_zero_iff hB).2 (Submodule.mem_sup_right hd)
  have complex_sign_to_zmod2 : (Submodule.projection A _ hA + Submodule.projection B _ hB - 1) v = c - d := by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.one_apply]
    rw [← hcx]
    conv_lhs => rw [hvs]
    rw [map_add, map_add, map_add, htc, htx, product_valuation_bound_relation_valuation_construction, htd]
    abel
  rw [complex_sign_to_zmod2]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left hc) (Submodule.mem_sup_right hd)

private theorem commutator_nilpotent_idempotent (hT : invariant_submodule_trace_decomposition) {e t f g : Module.End k V}
    (hfg : f * g = g * f) (htf : t * f * t = f * t) (divisibility_property_for_object : t * g * t = g * t)
    (hε : has_finite_dimensional_range (e + t - 1)) :
    has_finite_dimensional_range (e * f * e * g - e * g * e * f) ∧ stable_trace (e * f * e * g - e * g * e * f) = 0 := by
  have expand : ∀ σ ε : Module.End k V,
      (σ + ε) * f * (σ + ε) * g - (σ + ε) * g * (σ + ε) * f =
        (σ * f * σ * g - σ * g * σ * f) + ((σ * f) * (ε * g) - (ε * g) * (σ * f)) +
          ((σ * g) * (ε * f) - (ε * f) * (σ * g)) * (-1) + ((ε * f) * (ε * g) - (ε * g) * (ε * f)) := by
    intro σ ε
    noncomm_ring
  have house_zero_eq_zero_house_function_and_theta_polynomials : (1 - t) * f * (1 - t) * g - (1 - t) * g * (1 - t) * f = 0 := by
    have h : (1 - t) * f * (1 - t) * g - (1 - t) * g * (1 - t) * f =
        (1 - t) * (f * g - g * f) - (f * t - t * f * t) * g + (g * t - t * g * t) * f := by
      noncomm_ring
    rw [h, hfg, htf, divisibility_property_for_object]
    simp
  have he : e = (1 - t) + (e + t - 1) := by abel
  have hφ := expand (1 - t) (e + t - 1)
  rw [← he, house_zero_eq_zero_house_function_and_theta_polynomials, zero_add] at hφ
  rw [hφ]
  obtain ⟨r1, t1⟩ := commutator_nilpotent_trace_zero hT (x := (1 - t) * f) (y := (e + t - 1) * g)
    (Or.inr hε.le_mul_right_mono)
  obtain ⟨r2, t2⟩ := commutator_nilpotent_trace_zero hT (x := (1 - t) * g) (y := (e + t - 1) * f)
    (Or.inr hε.le_mul_right_mono)
  obtain ⟨real_inequality_convexity, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩ := commutator_nilpotent_trace_zero hT (x := (e + t - 1) * f) (y := (e + t - 1) * g)
    (Or.inr hε.le_mul_right_mono)
  refine ⟨(r1.add r2.le_mul_right_mono).add real_inequality_convexity, ?_⟩
  rw [trace_add_nilpotent hT (r1.add r2.le_mul_right_mono) real_inequality_convexity, trace_add_nilpotent hT r1 r2.le_mul_right_mono, mul_neg_one,
    trace_neg_nilpotent hT r2, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds]
  simp

private theorem trace_commutator_idempotent_factor (hT : invariant_submodule_trace_decomposition) {p e f g : Module.End k V}
    (hee : e * e = e) (hep : e * p = p)
    (bilinear_form_action_on_basis : has_finite_dimensional_range ((p - e) * f * e)) (main_theorem_assembly_3 : has_finite_dimensional_range ((p - e) * g * e))
    (phi_decomposition : has_finite_dimensional_range (e * f * e * g - e * g * e * f)) :
    stable_trace ((p * f * p * g - p * g * p * f) * e) = stable_trace (e * f * e * g - e * g * e * f) := by
  have hee' : ∀ x, e * (e * x) = e * x := fun x => by rw [← mul_assoc, hee]
  have hed : e * (p - e) = p - e := by rw [mul_sub, hep, hee]
  have e_lt_d : ∀ x, e * ((p - e) * x) = (p - e) * x := fun x => by rw [← mul_assoc, hed]
  have split : (p * f * p * g - p * g * p * f) * e =
      (e * f * e * g - e * g * e * f) * e +
        ((e * f) * ((p - e) * g * e) - ((p - e) * g * e) * (f * e)) +
        (((p - e) * f * e) * (g * e) - (e * g) * ((p - e) * f * e)) +
        ((p - e) * f * (p - e) * g * e - (p - e) * g * (p - e) * f * e) := by
    noncomm_ring
  have h_finite_dim_range : has_finite_dimensional_range ((e * f) * ((p - e) * g * e) - ((p - e) * g * e) * (f * e)) :=
    main_theorem_assembly_3.le_mul_left_mono.sub_2 main_theorem_assembly_3.le_mul_right_mono
  have c1 : stable_trace ((e * f) * ((p - e) * g * e) - ((p - e) * g * e) * (f * e)) = 0 := by
    rw [trace_sub_nilpotent hT main_theorem_assembly_3.le_mul_left_mono main_theorem_assembly_3.le_mul_right_mono, trace_mul_commute_nilpotent hT main_theorem_assembly_3,
      ← trace_mul_commute_nilpotent hT (x := f * e) main_theorem_assembly_3]
    have h1 : (p - e) * g * e * (e * f) = (p - e) * g * e * f := by simp only [mul_assoc, hee']
    have h2 : f * e * ((p - e) * g * e) = f * ((p - e) * g * e) := by simp only [mul_assoc, e_lt_d]
    rw [h1, h2, trace_mul_commute_nilpotent hT main_theorem_assembly_3, sub_self]
  have h_finite_dim_range_2 : has_finite_dimensional_range (((p - e) * f * e) * (g * e) - (e * g) * ((p - e) * f * e)) :=
    bilinear_form_action_on_basis.le_mul_right_mono.sub_2 bilinear_form_action_on_basis.le_mul_left_mono
  have c2 : stable_trace (((p - e) * f * e) * (g * e) - (e * g) * ((p - e) * f * e)) = 0 := by
    rw [trace_sub_nilpotent hT bilinear_form_action_on_basis.le_mul_right_mono bilinear_form_action_on_basis.le_mul_left_mono, trace_mul_commute_nilpotent hT (x := e * g) bilinear_form_action_on_basis,
      ← trace_mul_commute_nilpotent hT (x := g * e) bilinear_form_action_on_basis]
    have h1 : (p - e) * f * e * (e * g) = (p - e) * f * e * g := by simp only [mul_assoc, hee']
    have h2 : g * e * ((p - e) * f * e) = g * ((p - e) * f * e) := by simp only [mul_assoc, e_lt_d]
    rw [h1, h2, trace_mul_commute_nilpotent hT bilinear_form_action_on_basis, sub_self]
  have h3 : (p - e) * f * (p - e) * g * e - (p - e) * g * (p - e) * f * e =
      ((p - e) * f * e) * ((p - e) * g * e) - ((p - e) * g * e) * ((p - e) * f * e) := by
    simp only [mul_assoc, e_lt_d]
  obtain ⟨h_tower_monotone, matrix_divisibility_implies_subspace_preservation⟩ := commutator_nilpotent_trace_zero hT (x := (p - e) * f * e)
    (y := (p - e) * g * e) (Or.inl bilinear_form_action_on_basis)
  rw [← h3] at h_tower_monotone matrix_divisibility_implies_subspace_preservation
  have finite_dim_range : has_finite_dimensional_range ((e * f * e * g - e * g * e * f) * e) := phi_decomposition.le_mul_right_mono
  have c0 : stable_trace ((e * f * e * g - e * g * e * f) * e) = stable_trace (e * f * e * g - e * g * e * f) := by
    rw [← trace_mul_commute_nilpotent hT phi_decomposition]
    congr 1
    simp only [mul_sub, mul_assoc, hee']
  rw [split, trace_add_nilpotent hT ((finite_dim_range.add h_finite_dim_range).add h_finite_dim_range_2) h_tower_monotone, trace_add_nilpotent hT (finite_dim_range.add h_finite_dim_range) h_finite_dim_range_2,
    trace_add_nilpotent hT finite_dim_range h_finite_dim_range, c0, c1, c2, matrix_divisibility_implies_subspace_preservation]
  simp

end finite_dim_range_nilpotent_trace

open finite_dim_range_nilpotent_trace in
theorem main_theorem_implies_opaque_prop : conj_prop_a := by
  intro hT k V _ _ _ A B p f g h_44 hpid _ _ hfB hgB hfg h_sign_zmod2 h_first_5
  obtain ⟨def_bounded_approximation_arrays_2, _, hfA⟩ := h_sign_zmod2
  obtain ⟨eigenvector_condition_analytic_diophantine_approximation, _, hgA⟩ := h_first_5
  have hfg' : f * g = g * f := hfg
  obtain ⟨e, t, h_result_31, h_idem, h_teichmuller_zero, frobenius_limit, hε⟩ := exists_idempotent_decomposition_finite_dim_range_nilpotent_trace A B
  have hee : e * e = e := LinearMap.ext fun v => h_idem _ (h_result_31 v)
  have hpe : p * e = e := LinearMap.ext fun v => hpid _ (h_result_31 v)
  have hep : e * p = p := LinearMap.ext fun v => h_idem _ (h_44 v)
  have htf : t * f * t = f * t := LinearMap.ext fun v => frobenius_limit _ (hfB _ (h_teichmuller_zero v))
  have divisibility_property_for_object : t * g * t = g * t := LinearMap.ext fun v => frobenius_limit _ (hgB _ (h_teichmuller_zero v))
  have hkp : ∀ a ∈ A, (1 - p) a = 0 := fun a ha => by
    rw [LinearMap.sub_apply, Module.End.one_apply, hpid a ha, sub_self]
  have factorial_divisibility_preservation : ∀ a ∈ A, (p - e) a = 0 := fun a ha => by
    rw [LinearMap.sub_apply, hpid a ha, h_idem a ha, sub_self]
  have scaled_reduction : has_finite_dimensional_range ((1 - p) * f * p) := nilpotent_composition_with_range_kernel hkp h_44 hfA
  have m_theorem : has_finite_dimensional_range ((1 - p) * g * p) := nilpotent_composition_with_range_kernel hkp h_44 hgA
  have bilinear_form_action_on_basis : has_finite_dimensional_range ((p - e) * f * e) := nilpotent_composition_with_range_kernel factorial_divisibility_preservation h_result_31 hfA
  have main_theorem_assembly_3 : has_finite_dimensional_range ((p - e) * g * e) := nilpotent_composition_with_range_kernel factorial_divisibility_preservation h_result_31 hgA
  have commutator_has_finite_dim : has_finite_dimensional_range ((p * f * p * g - p * g * p * f) * p) := by
    have h : (p * f * p * g - p * g * p * f) * p =
        p * g * ((1 - p) * f * p) - p * f * ((1 - p) * g * p) + p * (f * g - g * f) * p := by
      noncomm_ring
    rw [h, hfg', sub_self, mul_zero, zero_mul, add_zero]
    exact scaled_reduction.le_mul_left_mono.sub_2 m_theorem.le_mul_left_mono
  have hφA : ∀ v, (p * f * p * g - p * g * p * f) v ∈ A := fun v => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply]
    exact A.sub_mem (h_44 _) (h_44 _)
  show eventually_finite_rank_endomorphism (p * f * p * g - p * g * p * f) ∧ stable_trace (p * f * p * g - p * g * p * f) = 0
  obtain ⟨hfin, pred_trace⟩ := trace_factor_through_projection hT hpid hφA commutator_has_finite_dim
  refine ⟨hfin, ?_⟩
  have step : stable_trace ((p * f * p * g - p * g * p * f) * p) =
      stable_trace ((p * f * p * g - p * g * p * f) * e) := by
    rw [← hpe, ← mul_assoc, ← trace_mul_commute_nilpotent hT (x := e) commutator_has_finite_dim]
    congr 1
    simp only [mul_sub, sub_mul, ← mul_assoc, hep]
  obtain ⟨phi_decomposition, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := commutator_nilpotent_idempotent hT hfg' htf divisibility_property_for_object hε
  rw [pred_trace, step, trace_commutator_idempotent_factor hT hee hep bilinear_form_action_on_basis main_theorem_assembly_3 phi_decomposition, house_zero_eq_zero_house_function_and_theta_polynomials]

end bounded_height_framework.reduced_basis_valuation
