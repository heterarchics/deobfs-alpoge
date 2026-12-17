module
public import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements.implication_single_b
open AlgebraicGeometry CategoryTheory bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness proper_integral_group_object_etale_derivations_galois_spectrum

variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k}

private theorem germ_satisfies_property_at_point {U : V.X.Opens} [Nonempty U] {y : V.X} (hy : y ∈ U) (s : Γ(V.X, U)) :
    formally_rational_at_point y (V.X.germToFunctionField U s) :=
  ⟨V.X.presheaf.germ U y hy s, Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hy s⟩

private theorem germ_to_function_field_basic_open {U : V.X.Opens} [Nonempty U] {y : V.X} (hy : y ∈ U) (s : Γ(V.X, U))
    (h : regular_and_invertible y (V.X.germToFunctionField U s)) : y ∈ V.X.basicOpen s := by
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hy s] at h
  exact (V.X.mem_basicOpen s y hy).2 (is_unit_iff_val_eq_zero.1 h)

private theorem germ_to_function_field_restriction {U U' : V.X.Opens} [Nonempty U] [Nonempty U'] (i : U' ≤ U) (s : Γ(V.X, U)) :
    V.X.germToFunctionField U' (V.X.presheaf.map (homOfLE i).op s) = V.X.germToFunctionField U s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ s

private theorem power_clearing_on_affine_open {U : V.X.Opens} (hU : IsAffineOpen U) [Nonempty U] (s : Γ(V.X, U))
    [Nonempty (V.X.basicOpen s)] (f : V.K) (hf : ∀ y ∈ V.X.basicOpen s, formally_rational_at_point y f) :
    ∃ e : ℕ, ∀ y ∈ U, formally_rational_at_point y (V.X.germToFunctionField U s ^ e * f) := by
  obtain ⟨t, rfl⟩ := (range_membership_iff_pointwise_condition (hU.basicOpen s) f).2 hf
  have := hU.isLocalization_basicOpen s
  obtain ⟨e, a, ha⟩ := IsLocalization.Away.surj s t
  have h := congrArg (V.X.germToFunctionField (V.X.basicOpen s)) ha
  simp only [map_mul, map_pow, RingHom.algebraMap_toAlgebra] at h
  rw [germ_to_function_field_restriction, germ_to_function_field_restriction] at h
  refine ⟨e, fun y hy => ?_⟩
  rw [mul_comm, h]
  exact germ_satisfies_property_at_point hy a

theorem affine_cover_with_local_data (U : V.X.affineOpens) (W : V.X → V.X.Opens) (kernel_nonzero : ∃ x, x ∈ U.1)
    (hW : ∀ x ∈ U.1, x ∈ W x) : ∃ (n : ℕ) (x : Fin n → V.X) (g c : Fin n → V.K), (∀ a, x a ∈ U.1) ∧
      (∀ a, ∀ y ∈ U.1, formally_rational_at_point y (g a) ∧ formally_rational_at_point y (c a) ∧ (regular_and_invertible y (g a) → y ∈ W (x a))) ∧
      ∑ a, c a * g a = 1 ∧ ∀ a f, (∀ y ∈ U.1, y ∈ W (x a) → formally_rational_at_point y f) →
        ∃ e : ℕ, ∀ y ∈ U.1, formally_rational_at_point y (g a ^ e * f) := by
  obtain ⟨x₀, hx₀⟩ := kernel_nonzero
  have hU := U.2
  have : Nonempty U.1 := ⟨⟨x₀, hx₀⟩⟩
  have hex : ∀ x : U.1, ∃ s : Γ(V.X, U.1), V.X.basicOpen s ≤ W x ∧ (x : V.X) ∈ V.X.basicOpen s :=
    fun x => hU.exists_basicOpen_le (V := W x) ⟨x, hW x x.2⟩ x.2
  choose σ sigma_exists h_val_ge_one using hex
  have h_deformation : Ideal.span (Set.range σ) = ⊤ := by
    rw [← hU.self_le_iSup_basicOpen_iff]
    intro y hy
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨σ ⟨y, hy⟩, ⟨y, hy⟩, rfl⟩, h_val_ge_one ⟨y, hy⟩⟩
  obtain ⟨n, c, s, hcs⟩ := Submodule.mem_span_set'.1
    (h_deformation ▸ Submodule.mem_top : (1 : Γ(V.X, U.1)) ∈ Ideal.span (Set.range σ))
  choose p hp using fun a => (s a).2
  refine ⟨n, fun a => (p a : V.X), fun a => V.X.germToFunctionField U.1 (σ (p a)),
    fun a => V.X.germToFunctionField U.1 (c a), fun a => (p a).2,
    fun a y hy => ⟨germ_satisfies_property_at_point hy _, germ_satisfies_property_at_point hy _,
      fun hu => sigma_exists _ (germ_to_function_field_basic_open hy _ hu)⟩, ?_, fun a f hf => ?_⟩
  · have h := congrArg (V.X.germToFunctionField U.1) hcs
    simpa [map_sum, hp, smul_eq_mul] using h
  · have : Nonempty (V.X.basicOpen (σ (p a))) := ⟨⟨_, h_val_ge_one (p a)⟩⟩
    exact power_clearing_on_affine_open hU _ f fun y hy => hf y (V.X.basicOpen_le _ hy) (sigma_exists _ hy)

theorem regularity_locus_is_open_local {ι : Type} [Finite ι] {x : V.X} (f : ι → V.K)
    (hf : ∀ i, formally_rational_at_point x (f i)) : ∃ O : V.X.Opens, x ∈ O ∧ ∀ y ∈ O, ∀ i, formally_rational_at_point y (f i) := by
  choose O h_x_ne_zero hO using fun i => definedness_locally_persistent (hf i)
  refine ⟨⟨⋂ i, (O i : Set V.X), isOpen_iInter_of_finite fun i => (O i).2⟩, Set.mem_iInter.2 h_x_ne_zero,
    fun y hy i => hO i y (Set.mem_iInter.1 hy i)⟩

end bounded_height_framework.distance_completeness.geometric_height_bound_statements.implication_single_b
