import Mathlib
set_option autoImplicit false

noncomputable section
namespace ideal_saturation_main_theorems.B.iterate_growth_properties
open MvPolynomial Set
open IntermediateField (adjoin)
open Filter hiding map map_map map_id

section
variable {σ k R S J : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
theorem gl_one_section_exists {f : MvPolynomial σ k} {m : ℕ} (h : f.IsHomogeneous m) (c : R) (y : σ → R) : aeval (c • y) f = c ^ m * aeval y f := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α u => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← h.degree_eq_sum_deg_support u]
  ring

theorem regular_add_scalar {G : J → MvPolynomial σ k} {c : R} {y : σ → R} {l : σ} (h_block_mul_vec : y l = 1)
    (hx : ∀ (f : MvPolynomial σ k) m, f.IsHomogeneous m → aeval (c • y) f = 0 → ∃ e : ℕ, X l ^ e * f ∈ Ideal.span (range G))
    {w : σ → S} (hw : ∀ j, aeval w (G j) = 0) (wl : w l = 1) (f : MvPolynomial σ k) (z : aeval y f = 0) : aeval w f = 0 := by
  obtain ⟨h, e⟩ : ∃ h, h = ∑ m ∈ Finset.range (f.totalDegree + 1), X l ^ (f.totalDegree - m) * homogeneousComponent m f := ⟨_, rfl⟩
  have a : h.IsHomogeneous f.totalDegree := e ▸ .sum _ _ _ fun m u => by
    have := (isHomogeneous_X_pow l (f.totalDegree - m)).mul (homogeneousComponent_isHomogeneous m f)
    rwa [Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.1 u))] at this
  have b : ∀ (T : Type) [CommRing T] [Algebra k T] (v : σ → T), v l = 1 → aeval v h = aeval v f := fun T _ _ v u => by
    conv_rhs => rw [← f.sum_homogeneousComponent]
    simp only [e, map_sum, map_mul, map_pow, aeval_X, u, one_pow, one_mul]
  obtain ⟨n, m⟩ := hx h _ a (by rw [gl_one_section_exists a, b R y h_block_mul_vec, z, mul_zero])
  have : aeval w (X l ^ n * h) = 0 := (Ideal.span_le.2 (range_subset_iff.2 hw) : _ ≤ RingHom.ker (aeval w : _ →ₐ[k] S)) m
  rwa [map_mul, map_pow, aeval_X, wl, one_pow, one_mul, b S w wl] at this

theorem implies_loc (g : MvPolynomial σ k) {Y : Option σ → R} {Z : Option σ → S} (h : ∀ f : MvPolynomial σ k, aeval (Y ∘ some) f = 0 → aeval (Z ∘ some) f = 0)
    (hY : aeval (Y ∘ some) g * Y none = 1) (morphism_evaluation_at_points : aeval (Z ∘ some) g * Z none = 1) (F : MvPolynomial (Option σ) k) (z : aeval Y F = 0) :
    aeval Z F = 0 := by
  obtain ⟨n, f, e⟩ : ∃ (n : ℕ) (f : MvPolynomial σ k), ∀ (T : Type) [CommRing T] [Algebra k T] (V : Option σ → T),
      aeval (V ∘ some) g * V none = 1 → aeval (V ∘ some) g ^ n * aeval V F = aeval (V ∘ some) f := by
    clear z
    induction F using MvPolynomial.induction_on with
    | C a => exact ⟨0, C a, fun T _ _ V _ => by simp⟩
    | add p q a b =>
      obtain ⟨n, f, a⟩ := a
      obtain ⟨n', f', b⟩ := b
      exact ⟨n + n', g ^ n' * f + g ^ n * f', fun T _ _ V u => by
        simp only [map_add, map_mul, map_pow, ← a T V u, ← b T V u]; ring⟩
    | mul_X p o a =>
      obtain ⟨n, f, a⟩ := a
      cases o with
      | none => exact ⟨n + 1, f, fun T _ _ V u => by
          rw [map_mul, aeval_X, ← a T V u]; linear_combination aeval (V ∘ some) g ^ n * aeval V p * u⟩
      | some i => exact ⟨n, f * X i, fun T _ _ V u => by rw [map_mul, map_mul, aeval_X, aeval_X, ← a T V u, mul_assoc]; rfl⟩
  have := (e S Z morphism_evaluation_at_points).trans (h f (by rw [← e R Y hY, z, mul_zero]))
  exact ((IsUnit.of_mul_eq_one _ morphism_evaluation_at_points).pow n).mul_right_eq_zero.1 this

variable {τ : Type} (G : J → MvPolynomial σ k) (g c : MvPolynomial σ k) (l : σ) (a : τ → MvPolynomial σ k) (p : σ → MvPolynomial τ k)
  (q χ : MvPolynomial τ k)
def lattice_reindexing_linear_maps : J ⊕ Bool → MvPolynomial (Option σ) k := Sum.elim (fun j => rename some (G j)) fun b => bif b then X (some l) - 1 else rename some g * X none - 1
def pointwise_subset_of_family_eq : τ → MvPolynomial (Option σ) k := fun i => rename some (a i) * X none
def lifted_relations : σ ⊕ Bool → MvPolynomial (Option σ) k := Sum.elim (fun j => X (some j) * bind₁ (pointwise_subset_of_family_eq a) q - bind₁ (pointwise_subset_of_family_eq a) (p j))
  fun b => bif b then bind₁ (pointwise_subset_of_family_eq a) χ else bind₁ (pointwise_subset_of_family_eq a) q * (rename some c * X none) - 1
theorem lifted_generators_map_compat {B : Type} [CommRing B] (φ : k →+* B) (i) : map φ (lattice_reindexing_linear_maps G g l i) = lattice_reindexing_linear_maps (fun j => map φ (G j)) (map φ g) l i := by
  obtain i | _ | _ := i <;> simp [lattice_reindexing_linear_maps, map_rename]
theorem lifted_relations_map_compat {B : Type} [CommRing B] (φ : k →+* B) (i) :
    map φ (lifted_relations c a p q χ i) = lifted_relations (map φ c) (fun j => map φ (a j)) (fun j => map φ (p j)) (map φ q) (map φ χ) i := by
  have : (fun j => map φ (pointwise_subset_of_family_eq a j)) = pointwise_subset_of_family_eq fun j => map φ (a j) := _root_.funext fun j => by simp [pointwise_subset_of_family_eq, map_rename]
  obtain i | _ | _ := i <;> simp [lifted_relations, map_rename, map_bind₁, this]
theorem lifted_generators_vanishing_iff (Y : Option σ → R) : (∀ i, aeval Y (lattice_reindexing_linear_maps G g l i) = 0) ↔
    (∀ j, aeval (Y ∘ some) (G j) = 0) ∧ aeval (Y ∘ some) g * Y none = 1 ∧ Y (some l) = 1 := by
  simp [lattice_reindexing_linear_maps, aeval_rename, sub_eq_zero]
theorem lifted_relations_vanishing_iff (Y : Option σ → R) {t : τ → R} (h : (fun i => aeval (Y ∘ some) (a i) * Y none) = t) : (∀ i, aeval Y (lifted_relations c a p q χ i) = 0) ↔
    (∀ j, Y (some j) * aeval t q = aeval t (p j)) ∧ aeval t q * (aeval (Y ∘ some) c * Y none) = 1 ∧ aeval t χ = 0 := by
  have : (fun j => aeval Y (pointwise_subset_of_family_eq a j)) = t := h ▸ _root_.funext fun j => by simp [pointwise_subset_of_family_eq, aeval_rename]
  simp [lifted_relations, aeval_rename, aeval_bind₁, sub_eq_zero, this]
end

variable {σ κ Ω : Type} [Field Ω]
theorem exp_split_pi_i_16 (y : Ω) : ∀ᶠ T : Finset Ω in atTop, ∀ A : Subring Ω, ↑T ⊆ (A : Set Ω) → y ∈ A :=
  (eventually_ge_atTop {y}).mono fun _ h _ u => u (h (Finset.mem_singleton_self y))
theorem torus_section (P : MvPolynomial σ Ω) : ∀ᶠ T : Finset Ω in atTop, ∀ A : Subring Ω, ↑T ⊆ (A : Set Ω) → ∃ P₀, map A.subtype P₀ = P := by
  refine ((eventually_all_finset P.support).2 fun α _ => exp_split_pi_i_16 (P.coeff α)).mono fun T h A u => ?_
  rw [P.as_sum]
  exact (map A.subtype).range.sum_mem fun α m => ⟨monomial α ⟨_, h α m A u⟩, map_monomial _ _ _⟩
theorem finite_set_witnesses_P [Fintype κ] {H : κ → MvPolynomial σ Ω} {F : MvPolynomial σ Ω} (h : F ∈ Ideal.span (range H)) : ∀ᶠ T : Finset Ω in atTop,
    ∀ A : Subring Ω, ↑T ⊆ (A : Set Ω) → ∀ (H₀ : κ → MvPolynomial σ A) F₀, (∀ i, map A.subtype (H₀ i) = H i) → map A.subtype F₀ = F →
      F₀ ∈ Ideal.span (range H₀) := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
  refine (eventually_all.2 fun i => torus_section (c i)).mono fun T h A u H₀ F₀ a b => ?_
  choose c₀ hc using fun i => h i A u
  exact Ideal.mem_span_range_iff_exists_fun.2 ⟨c₀, map_injective A.subtype A.subtype_injective (by simp only [map_sum, map_mul, a, b, hc])⟩

variable {R : Type} [Field R] [Algebra Ω R]
theorem den [Fintype κ] {y : σ → R} (h : adjoin Ω (range y) = ⊤) (v : κ → R) :
    ∃ (g : MvPolynomial σ Ω) (a : κ → MvPolynomial σ Ω), aeval y g ≠ 0 ∧ ∀ i, v i * aeval y g = aeval y (a i) := by
  classical
  have : ∀ i, ∃ r s : MvPolynomial σ Ω, aeval y s ≠ 0 ∧ v i * aeval y s = aeval y r := fun i => by
    obtain ⟨r, s, e⟩ := (IntermediateField.mem_adjoin_range_iff Ω y (v i)).1 (h.ge trivial)
    by_cases z : aeval y s = 0
    · exact ⟨0, 1, by simp, by simp [e, z]⟩
    · exact ⟨r, s, z, by rw [e, div_mul_cancel₀ _ z]⟩
  choose r s h1 h2 using this
  refine ⟨∏ i, s i, fun i => r i * ∏ j ∈ Finset.univ.erase i, s j, by rw [_root_.map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => h1 i,
    fun i => by rw [← Finset.mul_prod_erase _ s (Finset.mem_univ i), map_mul, map_mul, ← mul_assoc, h2]⟩
theorem ratio_in_field {x : σ → R} {l : σ} (n : x l ≠ 0) (h : adjoin Ω {w | ∃ i j, w = x i / x j} = ⊤) : adjoin Ω (range ((x l)⁻¹ • x)) = ⊤ := by
  refine top_unique (h.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))
  rintro _ ⟨i, j, rfl⟩
  rw [← mul_div_mul_left _ _ (inv_ne_zero n)]
  exact div_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)

variable (Ω) in
def generic_point_structure {J : Type} (G : J → MvPolynomial σ Ω) (x : σ → R) : Prop := (x ≠ 0 ∧ ∀ (f : MvPolynomial σ Ω) (m : ℕ), f.IsHomogeneous m →
  ((∀ l, ∃ e : ℕ, X l ^ e * f ∈ Ideal.span (range G)) ↔ aeval x f = 0)) ∧ adjoin Ω {w | ∃ i j, w = x i / x j} = ⊤
theorem fin2_decompose {J : Type} {G : J → MvPolynomial σ Ω} {x : σ → R} {d : ℕ} (hom : ∀ j, (G j).IsHomogeneous d) (h : generic_point_structure Ω G x) {l : σ}
    (n : x l ≠ 0) : ∃ y : σ → R, y l = 1 ∧ adjoin Ω (range y) = ⊤ ∧ (∀ j, aeval y (G j) = 0) ∧ ∀ (S : Type) [CommRing S] [Algebra Ω S]
      (w : σ → S), (∀ j, aeval w (G j) = 0) → w l = 1 → ∀ f : MvPolynomial σ Ω, aeval y f = 0 → aeval w f = 0 :=
  ⟨(x l)⁻¹ • x, inv_mul_cancel₀ n, ratio_in_field n h.2, fun j => by
    rw [gl_one_section_exists (hom j), (h.1.2 _ d (hom j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩, mul_zero],
    fun S _ _ w a b => regular_add_scalar (c := x l) (y := (x l)⁻¹ • x) (l := l) (inv_mul_cancel₀ n) (fun f m u z => (h.1.2 f m u).2 (by rwa [smul_inv_smul₀ n] at z) l) a b⟩

theorem from_avg {J τ : Type} [IsAlgClosed Ω] [Fintype J] [Fintype σ] [Fintype τ] {d : ℕ} {G : J → MvPolynomial σ Ω} {x : σ → R} {t : τ → R}
    {χ : MvPolynomial τ Ω} (hom : ∀ j, (G j).IsHomogeneous d) (h : generic_point_structure Ω G x) (ht : adjoin Ω (range t) = ⊤) (hχ : aeval t χ = 0) :
    ∃ T : Set Ω, T.Finite ∧ ∀ (A : Subring Ω) (G₀ : J → MvPolynomial σ A) (χ₀ : MvPolynomial τ A) (L R' : Type) [Field L] [Field R']
      [Algebra L R'] (ψ : A →+* L) (x' : σ → R'), T ⊆ A → (fun j => map A.subtype (G₀ j)) = G → map A.subtype χ₀ = χ →
        generic_point_structure L (fun j => map ψ (G₀ j)) x' → ∃ t' : τ → R', adjoin L (range t') = ⊤ ∧ aeval t' (map ψ χ₀) = 0 := by
  obtain ⟨l, n⟩ := Function.ne_iff.1 h.1.1
  obtain ⟨y, parameter_y_at_least_one, y2, h_zero_set_cover, def_delta_weighted_term⟩ := fin2_decompose hom h n
  obtain ⟨q, p, q0, hp⟩ := den ht y
  obtain ⟨g, a, g_at_base, ha⟩ := den y2 fun o : Option τ => o.elim (aeval t q)⁻¹ t
  obtain ⟨Y, covering_property_fast_growing_bounds_algebraic, rfl⟩ : ∃ Y : Option σ → R, aeval y g * Y none = 1 ∧ Y ∘ some = y :=
    ⟨fun o => o.elim (aeval y g)⁻¹ y, mul_inv_cancel₀ g_at_base, rfl⟩
  have mem : ∀ F, aeval Y F = 0 → F ∈ Ideal.span (range (lattice_reindexing_linear_maps G g l)) := fun F z => by
    have e : ∀ F, aeval (fun o => Ideal.Quotient.mkₐ Ω (Ideal.span (range (lattice_reindexing_linear_maps G g l))) (X o)) F = 0 ↔ F ∈ Ideal.span (range (lattice_reindexing_linear_maps G g l)) :=
      fun F => by
        rw [← comp_aeval_apply, aeval_X_left_apply]
        exact Ideal.Quotient.eq_zero_iff_mem
    obtain ⟨box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := (lifted_generators_vanishing_iff G g l _).1 fun i => (e _).2 (Ideal.subset_span ⟨i, rfl⟩)
    exact (e F).1 (implies_loc g (def_delta_weighted_term _ _ box_power card_le_two_pow_threshold) covering_property_fast_growing_bounds_algebraic box_scalar_multiple F z)
  have hF := (lifted_relations_vanishing_iff (a none) (fun i => a (some i)) p q χ Y (_root_.funext fun i => by
    rw [← ha (some i), mul_assoc, covering_property_fast_growing_bounds_algebraic, mul_one]; rfl)).2 ⟨hp, by rw [← ha none, mul_assoc, covering_property_fast_growing_bounds_algebraic, mul_one]; exact mul_inv_cancel₀ q0, hχ⟩
  obtain ⟨m, m1, rho_inv_mul_eq_one⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top (aeval Y : _ →ₐ[Ω] R))
  obtain ⟨Z, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 m1
  have morphism_evaluation_at_points : ∀ i, eval Z (lattice_reindexing_linear_maps G g l i) = 0 := fun i =>
    (mem_vanishingIdeal_singleton_iff Z _).1 (rho_inv_mul_eq_one ((lifted_generators_vanishing_iff G g l Y).2 ⟨h_zero_set_cover, covering_property_fast_growing_bounds_algebraic, parameter_y_at_least_one⟩ i))
  obtain ⟨T, ⟨⟨t1, t2⟩, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en⟩, height_decrease_and_nor_bound_conclusion, relation_implies_algebraicity_lie_lattice_entry_bounds⟩ := ((((torus_section g).and (torus_section q)).and ((eventually_all.2 fun o => torus_section (a o)).and
    (eventually_all.2 fun j => torus_section (p j)))).and ((eventually_all.2 fun o => exp_split_pi_i_16 (Z o)).and (eventually_all.2 fun i => finite_set_witnesses_P (mem _ (hF i))))).exists
  refine ⟨T, T.finite_toSet, ?_⟩
  rintro A G χ L R' _ _ _ ψ x' u rfl rfl h'
  obtain ⟨g, rfl⟩ := t1 A u
  obtain ⟨q, rfl⟩ := t2 A u
  choose a' a_prime_decomposition using fun o => bound_on_bind_one_pow_height_bound_parameters o A u
  choose p' poly_range_in_domain using fun j => symplectic_action_implies_matrix_en j A u
  obtain ⟨term_one_x, total_scale, power_p_minus_one_in_closure⟩ := (lifted_generators_vanishing_iff (fun j => map ψ (G j)) (map ψ g) l (ψ ∘ fun o => ⟨Z o, height_decrease_and_nor_bound_conclusion o A u⟩)).1 fun i => by
    rw [← lifted_generators_map_compat, aeval_eq_eval, ← map_eval, A.subtype_injective (a₂ := 0) ((map_eval A.subtype _ _).trans (by
      rw [lifted_generators_map_compat]; exact morphism_evaluation_at_points i)), map_zero]
  generalize (ψ ∘ fun o => ⟨Z o, height_decrease_and_nor_bound_conclusion o A u⟩) = V at term_one_x total_scale power_p_minus_one_in_closure
  have n' : x' l ≠ 0 := fun z => by
    obtain ⟨e, w⟩ := (h'.1.2 (X l) 1 (isHomogeneous_X L l)).2 ((aeval_X x' l).trans z) l
    have : aeval (V ∘ some) (X l ^ e * X l : MvPolynomial σ L) = 0 :=
      (Ideal.span_le.2 (range_subset_iff.2 term_one_x) : _ ≤ RingHom.ker (aeval (V ∘ some) : _ →ₐ[L] L)) w
    simp [power_p_minus_one_in_closure] at this
  obtain ⟨y', box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound⟩ := fin2_decompose (fun j => (IsHomogeneous.of_map A.subtype_injective (hom j)).map ψ) h' n'
  obtain ⟨Y', index_three, rfl⟩ : ∃ Y : Option σ → R', aeval y' (map ψ g) * Y none = 1 ∧ Y ∘ some = y' :=
    ⟨fun o => o.elim (aeval y' (map ψ g))⁻¹ y', mul_inv_cancel₀ fun z => left_ne_zero_of_mul_eq_one total_scale (complex_expression_le_bound L _ term_one_x power_p_minus_one_in_closure _ z), rfl⟩
  obtain ⟨f1, f2, pair_three_eq_not⟩ := (lifted_relations_vanishing_iff (map ψ (a' none)) (fun i => map ψ (a' (some i))) (fun j => map ψ (p' j)) (map ψ q) (map ψ χ) Y' rfl).1
    fun i => by
      rw [← lifted_relations_map_compat]
      exact (Ideal.span_le.2 (range_subset_iff.2 fun o => (congrArg (aeval Y') (lifted_generators_map_compat G g l ψ o)).trans
        ((lifted_generators_vanishing_iff _ _ l Y').2 ⟨card_le_two_pow_threshold, index_three, box_power⟩ o)) : _ ≤ RingHom.ker ((aeval Y' : _ →ₐ[L] R').toRingHom.comp (map ψ)))
        (relation_implies_algebraicity_lie_lattice_entry_bounds i A u (lattice_reindexing_linear_maps G g l) _ (lifted_generators_map_compat G g l _) (by simp only [lifted_relations_map_compat, a_prime_decomposition, poly_range_in_domain]))
  refine ⟨_, top_unique (box_scalar_multiple.ge.trans (IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 fun j => ?_))), pair_three_eq_not⟩
  exact (IntermediateField.mem_adjoin_range_iff L _ _).2 ⟨_, _, eq_div_of_mul_eq (left_ne_zero_of_mul_eq_one f2) (f1 j)⟩
end ideal_saturation_main_theorems.B.iterate_growth_properties
