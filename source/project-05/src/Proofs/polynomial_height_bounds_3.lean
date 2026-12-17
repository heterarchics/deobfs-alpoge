module
public import Proofs.valuation_height_bound_2
public import Proofs.valuation_ring_homomorphism_3
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.homogenization_height_bounds
open NumberField MvPolynomial bounded_height_framework.V.algebraic_independence_bounding derivations_and_power_series_independence

theorem aeval_option_map {k R : Type} [CommRing k] [CommRing R] [Algebra k R] {r : ℕ} (θ : k)
    (p : MvPolynomial (Option (Fin (r + 1))) ℤ) (u : Fin (r + 1) → R) :
    aeval u (main_theorem_41 θ p) = aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k R θ) u) p := by
  induction p using MvPolynomial.induction_on with
  | C m => simp [main_theorem_41]
  | add p p' hp hp' => simp only [main_theorem_41, map_add] at hp hp' ⊢; rw [hp, hp']
  | mul_X p v hp =>
    simp only [main_theorem_41, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

theorem valuation_ring_aeval_property {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F) {n : Type} (u : n → K)
    (hu : ∀ l, u l ∈ z.A) (p : MvPolynomial n ℤ) :
    aeval u p ∈ z.A ∧ z.val (aeval u p) = aeval (fun l => z.val (u l)) p := by
  induction p using MvPolynomial.induction_on with
  | C m =>
    have hm : ((m : ℤ) : K) ∈ z.A := intCast_mem z.A m
    have e1 : aeval u (C m : MvPolynomial n ℤ) = (m : K) := by simp
    have e2 : aeval (fun l => z.val (u l)) (C m : MvPolynomial n ℤ) = (m : F) := by simp
    rw [e1, e2]
    refine ⟨hm, ?_⟩
    simp only [bounded_height_framework.V.pointed_stalk_hom.val, dif_pos hm]
    have : (⟨(m : K), hm⟩ : z.A) = (m : z.A) := Subtype.ext (by simp)
    rw [this, map_intCast]
  | add p p' hp hp' =>
    refine ⟨by rw [map_add]; exact z.A.add_mem hp.1 hp'.1, ?_⟩
    rw [map_add, map_add, valuations_heights.val_additive_on_A_height_and_valuation_bounds z hp.1 hp'.1, hp.2, hp'.2]
  | mul_X p l hp =>
    refine ⟨by rw [map_mul, aeval_X]; exact z.A.mul_mem hp.1 (hu l), ?_⟩
    rw [map_mul, map_mul, aeval_X, aeval_X, valuations_heights.valuation_preserves_multiplication_algebraic_independence_derivations_2 z hp.1 (hu l), hp.2]

theorem gen_option_elim_is_top {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K] {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {r : ℕ} {ξ : Fin (r + 1) → K}
    (hξ : IntermediateField.adjoin k (Set.range ξ) = ⊤) :
    gen (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) ξ) = ⊤ := by
  set S := gen (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) ξ) with hS
  have h_theta_maps_to_s : algebraMap k K θ ∈ S := IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
  have h_xi_in_s : ∀ l, ξ l ∈ S := fun l => IntermediateField.subset_adjoin ℚ _ ⟨some l, rfl⟩
  have hk : ∀ c : k, algebraMap k K c ∈ S := by
    intro c
    have hc : c ∈ IntermediateField.adjoin ℚ {θ} := by rw [hθ]; exact IntermediateField.mem_top
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact h_theta_maps_to_s
    | algebraMap x =>
      rw [← IsScalarTower.algebraMap_apply]
      exact S.algebraMap_mem x
    | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact S.mul_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact S.inv_mem hx
  let etale_adic_lifting : IntermediateField k K :=
    { S.toSubfield with algebraMap_mem' := hk }
  have hle : IntermediateField.adjoin k (Set.range ξ) ≤ etale_adic_lifting :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨l, rfl⟩; exact h_xi_in_s l)
  rw [hξ] at hle
  refine eq_top_iff.2 fun x _ => ?_
  exact hle (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField k K))

variable {k : Type} [Field k] {r : ℕ} {w_type : Type} {ρ : w_type → MvPolynomial (Fin (r + 1)) k}

theorem chart_hom_existence [CharZero k] {G : ℕ → ℕ} (h_hypothesis_2 : valuation_extension_existence_derivation_height_main G) {θ : k} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    {K : Type} [Field K] [CharZero K] [Algebra k K] {ξ : Fin (r + 1) → K}
    (hξ : IntermediateField.adjoin k (Set.range ξ) = ⊤) {τ : Type} [Fintype τ] (y : τ → K)
    (hy : AlgebraicIndependent ℚ y) (n : ℕ) (hcard : Fintype.card τ ≤ n) (hr : r + 2 ≤ n)
    (h_bounded_dependence_17 : bounded_dependence_with_constant n y (algebraMap k K θ)) (h_xi_pow_eq_one : ∀ l, bounded_dependence_with_constant n y (ξ l)) :
    ∃ h : MvPolynomial (Option (Fin (r + 1))) ℤ, bounded_height_number_field_structure (G n) h ∧
      aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) ξ) h ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (x : Fin (r + 1) → F),
        (∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval x p = 0) →
        aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k F θ) x) h ≠ 0 →
        ∃ shifted_embedding_plus : bounded_height_framework.V.pointed_stalk_hom K F, has_basis_decomposition n y shifted_embedding_plus ∧ shifted_embedding_plus.val (algebraMap k K θ) = algebraMap k F θ ∧
          ∀ l, shifted_embedding_plus.val (ξ l) = x l := by
  classical
  let E : alg_indep_data_algebraic_independence_bounding := ⟨K, τ, y, hy⟩
  let w : Option (Fin (r + 1)) → K := fun v => v.elim (algebraMap k K θ) ξ
  have bounded_submodule_family : E.good_tuple_structure_truncated_gauge_approximation n w := by
    refine ⟨hcard, by simp [hr], fun v => ?_⟩
    cases v with
    | none => exact h_bounded_dependence_17
    | some l => exact h_xi_pow_eq_one l
  obtain ⟨h, hh, hw0, existence_special_eigenvector⟩ := h_hypothesis_2 E n (Option (Fin (r + 1))) w bounded_submodule_family (gen_option_elim_is_top hθ hξ)
  refine ⟨h, hh, hw0, fun F _ _ x hspec hx => ?_⟩
  have homogeneous_submodule_as_span : structure_equivalence_under_substitution w (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k F θ) x) := by
    intro f hf
    rw [← aeval_option_map] at hf ⊢
    exact hspec _ hf
  obtain ⟨shifted_embedding_plus, hD, boolean_component_weight⟩ := existence_special_eigenvector F _ homogeneous_submodule_as_span hx
  exact ⟨shifted_embedding_plus, hD, boolean_component_weight none, fun l => boolean_component_weight (some l)⟩

section sizes
open MvPolynomial

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P 0).1 hg hP

theorem g_tightness_mul {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (hQ : bounded_height_number_field_structure g' Q) :
    bounded_height_number_field_structure (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem poly_variable_degree_bound {σ : Type} (i : σ) : bounded_height_number_field_structure 1 (X i : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 1 1 0 0).2.2.1 i

theorem evaluation_divisibility_monotone {τ R : Type} [CommRing R] {y : τ → R} {x : R} {g g' : ℕ} (hg : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding hg hb, he⟩

theorem implies_homogenization_height_bounds {k : Type} [Field k] {r : ℕ} {g : ℕ} {θ : k} {p : MvPolynomial (Fin (r + 1)) k}
    (hp : field_extension_data g θ p) : integer_lift_property g (fun _ : Unit => θ) p := by
  obtain ⟨q, hq, rfl⟩ := hp
  refine ⟨rename (fun v : Option (Fin (r + 1)) => v.elim (Sum.inl ()) Sum.inr) q,
    (bounded_poly_closure_properties_holds _ _ g g q 0).2.2.2.2.2.2.2.2.2.1 hq _, ?_⟩
  rw [aeval_rename]
  unfold main_theorem_41
  exact congrArg (fun f => aeval f q) (funext fun v => by cases v <;> rfl)

theorem mono_degree_homogenization_height_bounds_3 {γ k : Type} [Field k] {r : ℕ} {g g' : ℕ} {c : γ → k} {p : MvPolynomial (Fin (r + 1)) k}
    (hg : g ≤ g') (hp : integer_lift_property g c p) : integer_lift_property g' c p := by
  obtain ⟨q, hq, he⟩ := hp
  exact ⟨q, poly_degree_monotone_algebraic_independence_bounding hg hq, he⟩

theorem relation_monotone_in_degree_degree_monotonicity_and_splitting {γ k : Type} [Fintype γ] [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.good_basis_structure_derivation_height_main o ξ} {g g' : ℕ} {c : γ → k} {U : Finset γ}
    {T : Finset (Fin (r + 1))} (hΦ : Φ.setup_satisfies_conditions g c U T) (hg : g ≤ g') : Φ.setup_satisfies_conditions g' c U T := by
  obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := hΦ
  refine ⟨h1, h2.trans hg, fun a b l => ?_, h4, h5, fun j => evaluation_divisibility_monotone hg (reduction_coordinate_height_dichotomy j), fun l =>
    ⟨evaluation_divisibility_monotone hg (h7 l).1, fun i => evaluation_divisibility_monotone hg ((h7 l).2 i)⟩⟩
  obtain ⟨q, hq, he⟩ := h3 a b l
  exact ⟨q, poly_degree_monotone_algebraic_independence_bounding hg hq, he⟩

theorem number_field_degree_bound_monotone {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} [Fintype ι]
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ} {g g' : ℕ} {θ : k} (h : bounded_complexity_condition_derivation_height_main g θ ρ ω)
    (hg : g ≤ g') : bounded_complexity_condition_derivation_height_main g' θ ρ ω := by
  obtain ⟨h1, ⟨μ, hμ, mu_factor, poly_vanishing_at_theta⟩, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := h
  refine ⟨h1, ⟨μ, hμ, poly_degree_monotone_algebraic_independence_bounding hg mu_factor, poly_vanishing_at_theta⟩, h3.trans hg, h4.trans hg, h5.trans hg, reduction_coordinate_height_dichotomy.trans hg,
    fun i => ?_, fun a b l => ?_⟩
  · obtain ⟨q, hq, he⟩ := h7 i
    exact ⟨q, poly_degree_monotone_algebraic_independence_bounding hg hq, he⟩
  · obtain ⟨q, hq, he⟩ := z_sub_x_ne_zero a b l
    exact ⟨q, poly_degree_monotone_algebraic_independence_bounding hg hq, he⟩

theorem algebraic_element_satisfies {k K τ : Type} [Field k] [Field K] [Algebra k K] {θ : k} {g : ℕ}
    (hμ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ bounded_height_number_field_structure g μ ∧ aeval (fun _ => θ) μ = 0) (y : τ → K) :
    bounded_dependence_with_constant g y (algebraMap k K θ) := by
  obtain ⟨μ, hμ, hb, he⟩ := hμ
  refine ⟨rename (fun _ : Unit => (none : Option τ)) μ, ?_, (bounded_poly_closure_properties_holds _ _ g g μ 0).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
  · exact fun h0 => hμ (rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h0, map_zero]))
  · rw [aeval_rename]
    have : ((fun o : Option τ => o.elim (algebraMap k K θ) y) ∘ fun _ : Unit => (none : Option τ)) =
        fun _ => algebraMap k K θ := rfl
    rw [this]
    have h2 := congrArg (algebraMap k K) he
    rw [map_zero, ← aeval_algebraMap_apply] at h2
    exact h2

theorem cone_val_aeval_preservation {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
    (z : bounded_height_framework.V.pointed_stalk_hom K F) {θ : k} (hθ : algebraMap k K θ ∈ z.A) (aeval_eq_theta : z.val (algebraMap k K θ) = algebraMap k F θ)
    {r : ℕ} (u : Fin (r + 1) → K) (hu : ∀ l, u l ∈ z.A) (p : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval u (main_theorem_41 θ p) ∈ z.A ∧ z.val (aeval u (main_theorem_41 θ p)) = aeval (fun l => z.val (u l)) (main_theorem_41 θ p) := by
  rw [aeval_option_map, aeval_option_map]
  obtain ⟨h1, h2⟩ := valuation_ring_aeval_property z (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) u)
    (fun v => by cases v with | none => exact hθ | some l => exact hu l) p
  refine ⟨h1, ?_⟩
  rw [h2]
  refine congrArg (fun f => aeval f p) (funext fun v => ?_)
  cases v with
  | none => exact aeval_eq_theta
  | some l => rfl

theorem totalDegree_bound_homogenization_height_bounds {k : Type} [Field k] {r : ℕ} (θ : k)
    (p : MvPolynomial (Option (Fin (r + 1))) ℤ) : (main_theorem_41 θ p).totalDegree ≤ p.totalDegree := by
  classical
  unfold main_theorem_41
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun i => d i) fun i _ => (totalDegree_pow _ _).trans ?_) (le_totalDegree hd)
  have h1 : (Option.elim i (C θ) X : MvPolynomial (Fin (r + 1)) k).totalDegree ≤ 1 := by
    cases i with
    | none => simp
    | some l => exact (totalDegree_X l).le
  calc d i * _ ≤ d i * 1 := Nat.mul_le_mul_left _ h1
    _ = d i := mul_one _

end sizes

end valuation_height_bounds_4.derivation_height_main.homogenization_height_bounds
