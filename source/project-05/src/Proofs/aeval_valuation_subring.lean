module
public import Proofs.projective_aeval_jacobian
public import Proofs.valuation_dominance_properties
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
namespace def_main_prop_8
open MvPolynomial gluing_data_structure_derivation_height_main
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}

private theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private theorem aeval_alg_hom_commute {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem iterated_aeval_compose {E T : Type} [Field E] [Algebra k E] [CommRing T] [Algebra k T] [Algebra E T]
    [IsScalarTower k E T] (t : Fin (r + 1) → T) (c : Fin (r + 1) → E)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim X fun m => C (c m)) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m)) p := by
  have := aeval_alg_hom_commute ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim X fun m => C (c m)) p
  have h_sum_elim_eq_2 : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim X (fun m => C (c m)) l)) = Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m) := by
    funext s
    cases s <;> simp
  rw [h_sum_elim_eq_2, AlgHom.restrictScalars_apply] at this
  exact this.symm

private theorem aeval_in_valuation_subring_mv_poly_coefficient_bounds {R K σ : Type} [CommSemiring R] [Field K] [Algebra R K] (O : ValuationSubring K)
    (hR : ∀ a, algebraMap R K a ∈ O) {z : σ → K} (hz : ∀ l, z l ∈ O) (p : MvPolynomial σ R) :
    aeval z p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hR a
  | add p q hp hq => simpa using O.add_mem _ _ hp hq
  | mul_X p i hp => simpa using O.mul_mem _ _ hp (hz i)

def group_law_bind1_substitution (G : ω.group_structure_data) {E : Type} [Field E] [Algebra k E] (Q : MvPolynomial (Fin (r + 1)) E)
    (c : Fin (r + 1) → E) (j : Fin G.n) : MvPolynomial (Fin (r + 1)) E :=
  bind₁ (fun l => (aeval (Sum.elim X fun m => C (c m)) (G.law j l) : MvPolynomial (Fin (r + 1)) E)) Q

private theorem group_law_bind1_aeval_commute (G : ω.group_structure_data) {E T : Type} [Field E] [Algebra k E] [CommRing T]
    [Algebra k T] [Algebra E T] [IsScalarTower k E T] (Q : MvPolynomial (Fin (r + 1)) E) (c : Fin (r + 1) → E)
    (j : Fin G.n) (t : Fin (r + 1) → T) :
    aeval t (group_law_bind1_substitution G Q c j) =
      aeval (fun l => aeval (Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m)) (G.law j l)) Q := by
  rw [group_law_bind1_substitution, aeval_bind₁]
  simp only [iterated_aeval_compose]

private theorem adjoin_contains_one (G : ω.group_structure_data) (hρ : aeval_scaling_coefficients ρ) {E K : Type} [Field E] [IsAlgClosed E]
    [Field K] [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K] {P : G.pointed_stalk_hom K}
    {ξ : Fin (r + 1) → K} (hP : P.compatibility_condition_extension_data_boundedness ξ) {o : Fin (r + 1)} (ho : ω.Λ o = ∅) (h_inr_eq_one : ξ o = 1)
    (S : G.pointed_stalk_hom E → Prop) (Q : MvPolynomial (Fin (r + 1)) E)
    (h : ∀ (p : G.pointed_stalk_hom E) (x : Fin (r + 1) → E), P.structure_equivalence_under_substitution E p → p.compatibility_condition_extension_data_boundedness x →
      ∃ (s : G.pointed_stalk_hom E) (c : Fin (r + 1) → E) (j : Fin G.n), S s ∧ s.compatibility_condition_extension_data_boundedness c ∧
        aeval (fun l => aeval (Sum.elim x c) (G.law j l)) Q ≠ 0) :
    ∃ (n : ℕ) (b : Fin n → MvPolynomial (Fin (r + 1)) E) (s : Fin n → G.pointed_stalk_hom E) (c : Fin n → Fin (r + 1) → E)
      (j : Fin n → Fin G.n), (∀ i, S (s i) ∧ (s i).compatibility_condition_extension_data_boundedness (c i)) ∧
      ∑ i, aeval ξ (b i) * aeval (fun l => aeval (Sum.elim ξ fun m => IsScalarTower.toAlgHom k E K (c i m))
        (G.law (j i) l)) Q = 1 := by
  classical
  let F : {t : G.pointed_stalk_hom E × (Fin (r + 1) → E) × Fin G.n // S t.1 ∧ t.1.compatibility_condition_extension_data_boundedness t.2.1} →
      MvPolynomial (Fin (r + 1)) E := fun t => group_law_bind1_substitution G Q t.1.2.1 t.1.2.2
  have htop : RingHom.ker (aeval ξ : MvPolynomial (Fin (r + 1)) E →ₐ[E] K) ⊔ Ideal.span (Set.range F) = ⊤ := by
    by_contra kernel_nonzero
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ kernel_nonzero
    obtain ⟨x, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 hM
    have hx : ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 := fun q hq =>
      (mem_vanishingIdeal_singleton_iff x q).1 (hle (Ideal.mem_sup_left (RingHom.mem_ker.2 hq)))
    have hxo : x o = 1 := by
      have := hx (X o - 1) (by simp [h_inr_eq_one])
      simpa [sub_eq_zero] using this
    have h_fun_eq : ∀ i, aeval x (ρ i) = 0 := fun i => by
      have := hx (map (algebraMap k E) (ρ i))
        (by rw [aeval_map_algebraMap]; exact pointed_stalk_hom.compatibility_condition_extension_data_boundedness.system_aeval_vanishing hρ hP i)
      rwa [aeval_map_algebraMap] at this
    obtain ⟨p, hp⟩ := pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ h_fun_eq ⟨o, ho, by rw [hxo]; exact one_ne_zero⟩
    obtain ⟨s, c, j, hs, hc, hQ⟩ := h p x ((pointed_stalk_hom.base_change_iff_aeval_vanishing hP hp h_inr_eq_one hxo).2 hx) hp
    apply hQ
    have hmem : F ⟨(s, c, j), hs, hc⟩ ∈ vanishingIdeal E {x} :=
      hle (Ideal.mem_sup_right (Ideal.subset_span ⟨_, rfl⟩))
    rw [mem_vanishingIdeal_singleton_iff, group_law_bind1_aeval_commute] at hmem
    simpa using hmem
  have h1 : (1 : MvPolynomial (Fin (r + 1)) E) ∈
      RingHom.ker (aeval ξ : MvPolynomial (Fin (r + 1)) E →ₐ[E] K) ⊔ Ideal.span (Set.range F) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨a, ha, z, hz, h_z_prop⟩ := Submodule.mem_sup.1 h1
  obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.1 hz
  choose t ht using fun i => (g i).2
  refine ⟨n, f, fun i => (t i).1.1, fun i => (t i).1.2.1, fun i => (t i).1.2.2, fun i => (t i).2, ?_⟩
  have := congrArg (aeval ξ) h_z_prop
  rw [map_add, RingHom.mem_ker.1 ha, zero_add, map_sum, map_one] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, map_mul, ← ht i, group_law_bind1_aeval_commute]

private theorem valuation_subring_cover_nonzero_coordinate (G : ω.group_structure_data) (hρ : aeval_scaling_coefficients ρ) {E K : Type} [Field E] [IsAlgClosed E]
    [Field K] [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K] {P : G.pointed_stalk_hom K}
    {ξ : Fin (r + 1) → K} (hP : P.compatibility_condition_extension_data_boundedness ξ) {o : Fin (r + 1)} (ho : ω.Λ o = ∅) (h_inr_eq_one : ξ o ≠ 0)
    (S : G.pointed_stalk_hom E → Prop) (Q : MvPolynomial (Fin (r + 1)) E) {e : ℕ} (hQ : Q.IsHomogeneous e) (he : 0 < e)
    (h : ∀ (p : G.pointed_stalk_hom E) (x : Fin (r + 1) → E), P.structure_equivalence_under_substitution E p → p.compatibility_condition_extension_data_boundedness x →
      ∃ (s : G.pointed_stalk_hom E) (c : Fin (r + 1) → E) (j : Fin G.n), S s ∧ s.compatibility_condition_extension_data_boundedness c ∧
        aeval (fun l => aeval (Sum.elim x c) (G.law j l)) Q ≠ 0) :
    ∃ AuxiliaryDataStructure : List (G.pointed_stalk_hom E × (Fin (r + 1) → K)),
      (∀ t ∈ AuxiliaryDataStructure, S t.1 ∧ (P - G.map hρ (IsScalarTower.toAlgHom k E K) t.1).compatibility_condition_extension_data_boundedness t.2 ∧ aeval t.2 Q ≠ 0) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, ξ l / ξ o ∈ O) →
        ∃ t ∈ AuxiliaryDataStructure, (∀ l, t.2 l ∈ O) ∧ (aeval t.2 Q)⁻¹ ∈ O := by
  classical
  obtain ⟨index_map_2, hP', h_eval_one, h_compat_ext⟩ : ∃ index_map_2 : Fin (r + 1) → K, P.compatibility_condition_extension_data_boundedness index_map_2 ∧ index_map_2 o = 1 ∧ ∀ l, index_map_2 l = ξ l / ξ o :=
    ⟨(ξ o)⁻¹ • ξ, hP.smul (inv_ne_zero h_inr_eq_one), by simp [h_inr_eq_one], fun l => by simp [div_eq_inv_mul]⟩
  obtain ⟨n, b, s, c, j, eval2_homogeneous_scaling_compatible_embedding_lifting, hsum⟩ := adjoin_contains_one G hρ hP' ho h_eval_one S Q h
  obtain ⟨y, hy⟩ : ∃ y : Fin n → Fin (r + 1) → K, ∀ i, y i =
      fun l => aeval (Sum.elim index_map_2 fun m => IsScalarTower.toAlgHom k E K (c i m)) (G.law (j i) l) :=
    ⟨_, fun _ => rfl⟩
  simp only [← hy] at hsum
  have hmem : ∀ i, aeval (y i) Q ≠ 0 → (s i, y i) ∈
      (List.ofFn fun i => (s i, y i)).filter fun t => aeval t.2 Q ≠ 0 := fun i h0 =>
    List.mem_filter.2 ⟨List.mem_ofFn.2 ⟨i, rfl⟩, by simpa using h0⟩
  refine ⟨(List.ofFn fun i => (s i, y i)).filter fun t => aeval t.2 Q ≠ 0, ?_, ?_⟩
  · intro t ht
    obtain ⟨hti, h_matrix_eq_2⟩ := List.mem_filter.1 ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hti
    have hQi : aeval (y i) Q ≠ 0 := by simpa using h_matrix_eq_2
    refine ⟨(eval2_homogeneous_scaling_compatible_embedding_lifting i).1, ?_, hQi⟩
    obtain ⟨l, hl⟩ : ∃ l, y i l ≠ 0 := by
      by_contra cubic_diophantine_bound_for_helper_fn
      push_neg at cubic_diophantine_bound_for_helper_fn
      apply hQi
      have hy0 : y i = (0 : K) • y i := by
        funext l
        simp [cubic_diophantine_bound_for_helper_fn l]
      rw [hy0, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hQ, zero_pow he.ne', zero_mul]
    have is_unit_preserved_under_ring_map := group_structure_data.base_change_map_ideal_hom_spec G hρ (IsScalarTower.toAlgHom k E K) (eval2_homogeneous_scaling_compatible_embedding_lifting i).2
    rw [hy i] at hl ⊢
    exact G.sound K P _ index_map_2 _ hP' is_unit_preserved_under_ring_map (j i) l hl
  · intro O hO h_ball_exists
    have h_valuation_le_one : ∀ a : k, algebraMap k K a ∈ O := fun a => by
      rw [IsScalarTower.algebraMap_apply k E K]
      exact hO _
    have h_key_input : ∀ i l, y i l ∈ O := fun i l => by
      rw [hy i]
      refine aeval_in_valuation_subring_mv_poly_coefficient_bounds O h_valuation_le_one (fun m => ?_) _
      cases m with
      | inl m => simpa [h_compat_ext] using h_ball_exists m
      | inr m => simpa using hO (c i m)
    have hbO : ∀ i, aeval index_map_2 (b i) ∈ O := fun i =>
      aeval_in_valuation_subring_mv_poly_coefficient_bounds O hO (fun l => by simpa [h_compat_ext] using h_ball_exists l) _
    have poly_unit_derivative : ∀ i, aeval (y i) Q ∈ O := fun i => aeval_in_valuation_subring_mv_poly_coefficient_bounds O hO (h_key_input i) _
    by_contra hno
    push_neg at hno
    have hlt : ∀ i, O.valuation (aeval (y i) Q) < 1 := by
      intro i
      by_cases h0 : aeval (y i) Q = 0
      · rw [h0, map_zero]
        exact zero_lt_one
      · have hnot := hno (s i, y i) (hmem i h0) (h_key_input i)
        refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (poly_unit_derivative i)) fun h1 => hnot ?_
        rw [← O.valuation_le_one_iff, map_inv₀, h1, inv_one]
    have boolean_component_weight := congrArg O.valuation hsum
    rw [map_one] at boolean_component_weight
    refine (ne_of_lt ?_) boolean_component_weight
    refine O.valuation.map_sum_lt one_ne_zero fun i _ => ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hbO i))) (hlt i)

theorem surjective_onto_interval (G : ω.group_structure_data) (hρ : aeval_scaling_coefficients ρ) {E K : Type} [Field E] [IsAlgClosed E] [Field K]
    [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K] {P : G.pointed_stalk_hom K} {ξ : Fin (r + 1) → K}
    (hP : P.compatibility_condition_extension_data_boundedness ξ) (S : G.pointed_stalk_hom E → Prop) (Q : MvPolynomial (Fin (r + 1)) E) {e : ℕ} (hQ : Q.IsHomogeneous e)
    (he : 0 < e)
    (h : ∀ (p : G.pointed_stalk_hom E) (x : Fin (r + 1) → E), P.structure_equivalence_under_substitution E p → p.compatibility_condition_extension_data_boundedness x →
      ∃ (s : G.pointed_stalk_hom E) (c : Fin (r + 1) → E) (j : Fin G.n), S s ∧ s.compatibility_condition_extension_data_boundedness c ∧
        aeval (fun l => aeval (Sum.elim x c) (G.law j l)) Q ≠ 0) :
    ∃ AuxiliaryDataStructure : List (G.pointed_stalk_hom E × (Fin (r + 1) → K)),
      (∀ t ∈ AuxiliaryDataStructure, S t.1 ∧ (P - G.map hρ (IsScalarTower.toAlgHom k E K) t.1).compatibility_condition_extension_data_boundedness t.2 ∧ aeval t.2 Q ≠ 0) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → minimal_at_v ω.Λ O ξ →
        ∃ t ∈ AuxiliaryDataStructure, (∀ l, t.2 l ∈ O) ∧ (aeval t.2 Q)⁻¹ ∈ O := by
  classical
  have key : ∀ o : Fin (r + 1), ∃ AuxiliaryDataStructure : List (G.pointed_stalk_hom E × (Fin (r + 1) → K)),
      (∀ t ∈ AuxiliaryDataStructure, S t.1 ∧ (P - G.map hρ (IsScalarTower.toAlgHom k E K) t.1).compatibility_condition_extension_data_boundedness t.2 ∧ aeval t.2 Q ≠ 0) ∧
      (ω.Λ o = ∅ → ξ o ≠ 0 → ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, ξ l / ξ o ∈ O) →
        ∃ t ∈ AuxiliaryDataStructure, (∀ l, t.2 l ∈ O) ∧ (aeval t.2 Q)⁻¹ ∈ O) := by
    intro o
    by_cases ho : ω.Λ o = ∅ ∧ ξ o ≠ 0
    · obtain ⟨AuxiliaryDataStructure, h1, h2⟩ := valuation_subring_cover_nonzero_coordinate G hρ hP ho.1 ho.2 S Q hQ he h
      exact ⟨AuxiliaryDataStructure, h1, fun _ _ => h2⟩
    · exact ⟨[], by simp, fun h1 h2 => (ho ⟨h1, h2⟩).elim⟩
  choose AuxiliaryDataStructure h_decomposition using key
  refine ⟨(List.finRange (r + 1)).flatMap AuxiliaryDataStructure, fun t ht => ?_, fun O hO hI => ?_⟩
  · obtain ⟨o, -, hto⟩ := List.mem_flatMap.1 ht
    exact (h_decomposition o).1 t hto
  · obtain ⟨o, ho, h_inr_eq_one, hl⟩ := hI
    obtain ⟨t, ht, t_in_o⟩ := (h_decomposition o).2 ho h_inr_eq_one O hO hl
    exact ⟨t, List.mem_flatMap.2 ⟨o, List.mem_finRange o, ht⟩, t_in_o⟩

end def_main_prop_8
end valuation_height_bounds_4.derivation_height_main
