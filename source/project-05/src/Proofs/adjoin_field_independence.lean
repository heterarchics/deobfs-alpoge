module
public import Proofs.derivation_height_bounds
public import Proofs.derivation_extension_kernel
public import Proofs.ideal_congruence_derivations
public import Proofs.number_field_embedding_construction
public import Proofs.derivation_transcendence_basis

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open Module MvPolynomial diophantine_approximation_height_bounds

namespace jacobian_criterion_and_field_adjoin_construction

theorem pair_eval_zero_when_unit (P : Pair) (hg : ∀ j, P.g j = 1 ∧ P.deg j = 0) {F : Type} [Field F] [NumberField F]
    (z : Fin (P.M + 1) → F) : P.defect_sum z = 0 := by
  obtain ⟨j₀, -⟩ := P.proper
  have h : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
      ¬ ∀ j, ∃ b, v.valuation F (aeval z (P.g j)) < v.valuation F (z b) ^ P.deg j := by
    intro v boolean_component_weight
    obtain ⟨b, hb⟩ := boolean_component_weight j₀
    rw [(hg j₀).1, (hg j₀).2] at hb
    simp at hb
  simp [Pair.defect_sum, h]

theorem algebraic_independence_contradiction (h_lv_zero : algebraic_independent_lower_bound) (P : Pair) (hn : 0 < P.n) (hg : ∀ j, P.g j = 1 ∧ P.deg j = 0)
    (f : Fin (P.n + 1) → P.K) (hf : ∀ i, P.decomposition_property 1 0 (f i))
    (hind : AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0)
    (hspec : ∃ (F' : Type) (_ : Field F') (_ : NumberField F'),
      ∀ A : Subalgebra ℚ P.K, A.FG → Nonempty (A →ₐ[ℚ] F')) : False := by
  obtain ⟨F', _, _, hF'⟩ := hspec
  obtain ⟨U, hU⟩ := h_lv_zero P 1 f hn hf hind F' 0
  obtain ⟨φ⟩ := hF' U.A U.fg
  have h := hU φ
  rw [pair_eval_zero_when_unit P hg] at h
  exact lt_irrefl _ h

variable {C : Type} [Field C] [CharZero C] {r N : ℕ}

def adjoin_y_gamma (y : Fin (r + 1) → C) (γ : Fin N → C) : IntermediateField ℚ C :=
  IntermediateField.adjoin ℚ (Set.range (Sum.elim y γ))

theorem y_mem_adjoin (y : Fin (r + 1) → C) (γ : Fin N → C) (l : Fin (r + 1)) :
    y l ∈ adjoin_y_gamma y γ :=
  IntermediateField.subset_adjoin _ _ ⟨Sum.inl l, rfl⟩

theorem gamma_mem_adjoin (y : Fin (r + 1) → C) (γ : Fin N → C) (j : Fin N) :
    γ j ∈ adjoin_y_gamma y γ :=
  IntermediateField.subset_adjoin _ _ ⟨Sum.inr j, rfl⟩

open Classical in
def mv_polynomial_var_image (y : Fin (r + 1) → C) (γ : Fin N → C) (j_invariant_like : Fin (N + 1) × Fin (r + 1)) : C :=
  (Fin.cons 1 γ : Fin (N + 1) → C) j_invariant_like.1 * if y j_invariant_like.2 = 0 then 1 else y j_invariant_like.2

theorem xi_l_in_extended_set (y : Fin (r + 1) → C) (γ : Fin N → C) (j_invariant_like : Fin (N + 1) × Fin (r + 1)) :
    mv_polynomial_var_image y γ j_invariant_like ∈ adjoin_y_gamma y γ := by
  refine mul_mem ?_ ?_
  · refine Fin.cases ?_ (fun j => ?_) j_invariant_like.1
    · simpa using one_mem _
    · simpa using gamma_mem_adjoin y γ j
  · split_ifs
    · exact one_mem _
    · exact y_mem_adjoin y γ _

theorem gamma_times_y_nonzero {y : Fin (r + 1) → C} {γ : Fin N → C} (hγ : ∀ j, γ j ≠ 0) (j_invariant_like : Fin (N + 1) × Fin (r + 1)) :
    mv_polynomial_var_image y γ j_invariant_like ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · refine Fin.cases ?_ (fun j => ?_) j_invariant_like.1
    · simp
    · simpa using hγ j
  · split_ifs with h
    · exact one_ne_zero
    · exact h

def swap_index_equiv (o : Fin (r + 1)) : Fin (N * (r + 1) + r + 1) ≃ Fin (N + 1) × Fin (r + 1) :=
  let e : Fin (N * (r + 1) + r + 1) ≃ Fin (N + 1) × Fin (r + 1) :=
    (finCongr (by ring)).trans finProdFinEquiv.symm
  e.trans (Equiv.swap (e 0) (0, o))

theorem swap_equiv_maps_zero (o : Fin (r + 1)) : swap_index_equiv (N := N) o 0 = (0, o) := by
  simp [swap_index_equiv]

theorem eval_at_unit_index {y : Fin (r + 1) → C} (γ : Fin N → C) {o : Fin (r + 1)} (hyo : y o = 1) :
    mv_polynomial_var_image y γ (0, o) = 1 := by
  simp [mv_polynomial_var_image, hyo]

theorem adjoin_generates_field {y : Fin (r + 1) → C} (γ : Fin N → C) {o : Fin (r + 1)} (hyo : y o = 1) :
    IntermediateField.adjoin ℚ (Set.range fun i => mv_polynomial_var_image y γ (swap_index_equiv o i)) = adjoin_y_gamma y γ := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact xi_l_in_extended_set y γ _
  · rintro _ ⟨l | j, rfl⟩
    · by_cases hl : y l = 0
      · simp [hl]
      · refine IntermediateField.subset_adjoin _ _ ⟨(swap_index_equiv o).symm (0, l), ?_⟩
        simp [mv_polynomial_var_image, hl]
    · refine IntermediateField.subset_adjoin _ _ ⟨(swap_index_equiv o).symm (j.succ, o), ?_⟩
      simp [mv_polynomial_var_image, hyo]

theorem adjoin_is_top_jacobian_criterion_and_field_adjoin_construction {y : Fin (r + 1) → C} (γ : Fin N → C) {o : Fin (r + 1)} (hyo : y o = 1) :
    IntermediateField.adjoin ℚ (Set.range fun i =>
      (⟨mv_polynomial_var_image y γ (swap_index_equiv o i), xi_l_in_extended_set y γ _⟩ : adjoin_y_gamma y γ)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hz : (z : C) ∈ (IntermediateField.adjoin ℚ (Set.range fun i =>
      (⟨mv_polynomial_var_image y γ (swap_index_equiv o i), xi_l_in_extended_set y γ _⟩ : adjoin_y_gamma y γ))).map (adjoin_y_gamma y γ).val := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact (adjoin_generates_field γ hyo).symm ▸ z.2
  obtain ⟨z', hz', z_decomposition⟩ := hz
  exact (Subtype.ext z_decomposition : z' = z) ▸ hz'

def shifted_pair (y : Fin (r + 1) → C) (γ : Fin N → C) (o : Fin (r + 1)) (hyo : y o = 1) (hγ : ∀ j, γ j ≠ 0) {n : ℕ}
    (shift_deriv : Basis (Fin n) (adjoin_y_gamma y γ) (Derivation ℚ (adjoin_y_gamma y γ) (adjoin_y_gamma y γ))) : Pair where
  K := adjoin_y_gamma y γ
  M := N * (r + 1) + r
  x i := ⟨mv_polynomial_var_image y γ (swap_index_equiv o i), xi_l_in_extended_set y γ _⟩
  x_zero := Subtype.ext (by simp [swap_equiv_maps_zero, eval_at_unit_index γ hyo])
  x_ne i h := gamma_times_y_nonzero hγ _ (congrArg Subtype.val h)
  adjoin_eq_top_4 := adjoin_is_top_jacobian_criterion_and_field_adjoin_construction γ hyo
  n := n
  shift_deriv := shift_deriv
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def away_ring_ideal_sheaf_smooth_resolution (y : Fin (r + 1) → C) (γ : Fin N → C) (o : Fin (r + 1)) (b : Fin (N * (r + 1) + r + 1)) :
    Subalgebra ℚ C :=
  Algebra.adjoin ℚ (Set.range fun i => mv_polynomial_var_image y γ (swap_index_equiv o i) / mv_polynomial_var_image y γ (swap_index_equiv o b))

theorem pair_membership_iff_subalgebra {y : Fin (r + 1) → C} {γ : Fin N → C} {o : Fin (r + 1)} (hyo : y o = 1)
    (hγ : ∀ j, γ j ≠ 0) {n : ℕ}
    (shift_deriv : Basis (Fin n) (adjoin_y_gamma y γ) (Derivation ℚ (adjoin_y_gamma y γ) (adjoin_y_gamma y γ)))
    (b : Fin (N * (r + 1) + r + 1)) (z : adjoin_y_gamma y γ) :
    z ∈ (shifted_pair y γ o hyo hγ shift_deriv).base_change_index b ↔ (z : C) ∈ away_ring_ideal_sheaf_smooth_resolution y γ o b := by
  have is_unit_preserved_under_ring_map : (Algebra.adjoin ℚ (Set.range fun i => (shifted_pair y γ o hyo hγ shift_deriv).x i / (shifted_pair y γ o hyo hγ shift_deriv).x b)).map
      (adjoin_y_gamma y γ).val = away_ring_ideal_sheaf_smooth_resolution y γ o b := by
    refine (AlgHom.map_adjoin _ _).trans (congrArg _ (Set.ext fun w => ⟨?_, ?_⟩))
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, rfl⟩
  constructor
  · intro hz
    rw [← is_unit_preserved_under_ring_map]
    exact ⟨z, hz, rfl⟩
  · intro hz
    rw [← is_unit_preserved_under_ring_map] at hz
    obtain ⟨z', hz', z_decomposition⟩ := hz
    exact (Subtype.ext z_decomposition : z' = z) ▸ hz'

theorem inverse_in_adjoin_jacobian_criterion_and_field_adjoin_construction {t : C} (ht : IsAlgebraic ℚ t) (h0 : t ≠ 0) : t ∈ Algebra.adjoin ℚ {t⁻¹} := by
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ht.inv]
  simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℚ t⁻¹)

open Classical in
theorem ratio_decomposition_jacobian_criterion_and_field_adjoin_construction (y : Fin (r + 1) → C) (γ : Fin N → C) (j j' : Fin (N + 1)) (l l' : Fin (r + 1)) :
    mv_polynomial_var_image y γ (j, l) / mv_polynomial_var_image y γ (j', l') =
      ((Fin.cons 1 γ : Fin (N + 1) → C) j / (Fin.cons 1 γ : Fin (N + 1) → C) j') *
        ((if y l = 0 then 1 else y l) / if y l' = 0 then 1 else y l') := by
  simp only [mv_polynomial_var_image]
  ring

theorem gamma_and_y_in_subalgebra {y : Fin (r + 1) → C} {γ : Fin N → C} {o : Fin (r + 1)} (hyo : y o = 1)
    (hγ : ∀ j, γ j ≠ 0) (h_card_gamma : ∀ j, IsAlgebraic ℚ (γ j)) (b : Fin (N * (r + 1) + r + 1)) :
    (∀ j, γ j ∈ away_ring_ideal_sheaf_smooth_resolution y γ o b) ∧ ∃ c, y c ≠ 0 ∧ ∀ l, y l / y c ∈ away_ring_ideal_sheaf_smooth_resolution y γ o b := by
  classical
  obtain ⟨⟨j', l'⟩, hb⟩ : ∃ p, swap_index_equiv (N := N) o b = p := ⟨_, rfl⟩
  have gen : ∀ j_invariant_like, mv_polynomial_var_image y γ j_invariant_like / mv_polynomial_var_image y γ (j', l') ∈ away_ring_ideal_sheaf_smooth_resolution y γ o b := fun j_invariant_like =>
    Algebra.subset_adjoin ⟨(swap_index_equiv o).symm j_invariant_like, by simp [hb]⟩
  set g : Fin (N + 1) → C := Fin.cons 1 γ with hg
  have hg0 : ∀ j, g j ≠ 0 := fun j => Fin.cases (by simp [hg]) (fun j => by simpa [hg] using hγ j) j
  have hga : ∀ j, IsAlgebraic ℚ (g j) := fun j => Fin.cases (by simpa [hg] using isAlgebraic_one)
    (fun j => by simpa [hg] using h_card_gamma j) j
  have hu0 : (if y l' = 0 then (1 : C) else y l') ≠ 0 := by split_ifs with h <;> simp [h]
  have hinv : (g j')⁻¹ ∈ away_ring_ideal_sheaf_smooth_resolution y γ o b := by
    have := gen (0, l')
    rw [ratio_decomposition_jacobian_criterion_and_field_adjoin_construction, div_self hu0, mul_one] at this
    simpa [hg] using this
  have hj' : g j' ∈ away_ring_ideal_sheaf_smooth_resolution y γ o b :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hinv) (inverse_in_adjoin_jacobian_criterion_and_field_adjoin_construction (hga j') (hg0 j'))
  have h_gj_eq_zero : ∀ j, g j ∈ away_ring_ideal_sheaf_smooth_resolution y γ o b := by
    intro j
    have h1 := gen (j, l')
    rw [ratio_decomposition_jacobian_criterion_and_field_adjoin_construction, div_self hu0, mul_one] at h1
    have := mul_mem h1 hj'
    rwa [div_mul_cancel₀ _ (hg0 j')] at this
  refine ⟨fun j => by simpa [hg] using h_gj_eq_zero j.succ, ?_⟩
  by_cases hl' : y l' = 0
  · refine ⟨o, by simp [hyo], fun l => ?_⟩
    rw [hyo, div_one]
    by_cases hl : y l = 0
    · rw [hl]; exact zero_mem _
    · have := gen (j', l)
      rw [ratio_decomposition_jacobian_criterion_and_field_adjoin_construction, div_self (hg0 j'), one_mul] at this
      simpa [hl, hl'] using this
  · refine ⟨l', hl', fun l => ?_⟩
    by_cases hl : y l = 0
    · rw [hl, zero_div]; exact zero_mem _
    · have := gen (j', l)
      rw [ratio_decomposition_jacobian_criterion_and_field_adjoin_construction, div_self (hg0 j'), one_mul] at this
      simpa [hl, hl'] using this

theorem aeval_in_valuation_subring_mv_poly_coefficient_bounds {k : Type} [Field k] [Algebra k C] {σ : Type} (S : Subalgebra ℚ C)
    (hk : ∀ t : k, algebraMap k C t ∈ S) {v : σ → C} (boolean_component_weight : ∀ l, v l ∈ S) (c : MvPolynomial σ k) : aeval v c ∈ S := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p l hp => simpa using mul_mem hp (boolean_component_weight l)

section Transfer
variable {E : Type} [Field E] [CharZero E] [Algebra E C]

theorem sum_derivations_apply_pointwise_growth_derivations_and_transcendence {R A M ι : Type} [CommSemiring R] [CommSemiring A] [AddCommMonoid M] [Algebra R A]
    [Module A M] [Module R M] (s : Finset ι) (f : ι → Derivation R A M) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

theorem lift_derivation_to_base (K₀ : IntermediateField ℚ C) (hE : ∀ e : E, IsAlgebraic ℚ (algebraMap E C e))
    (δ : Derivation ℚ K₀ K₀) : ∃ Δ : Derivation E C C, ∀ t : K₀, Δ (t : C) = (δ t : C) := by
  obtain ⟨h_delta_3, h₀⟩ := derivation_extension_and_kernel_structure.extend_derivation_C_to_K (E := ℚ) (C := K₀) (K := C) δ
  obtain ⟨v, boolean_component_weight⟩ := derivation_extension_and_kernel_structure.exists_over_prime (E := ℚ) (C := E) (K := C) h_delta_3
    fun e => derivation_extension_and_kernel_structure.derivation_vanishes_on_algebraic_derivation_extension_and_kernel_structure h_delta_3 (hE e)
  exact ⟨v, fun t => (boolean_component_weight _).trans (h₀ t)⟩

theorem derivation_expansion_dual_basis (K₀ : IntermediateField ℚ C) {m : ℕ} {t : Fin m → K₀} (ht : IsTranscendenceBasis ℚ t)
    (b' : Basis (Fin m) K₀ (Derivation ℚ K₀ K₀)) (hb' : ∀ i j, b' i (t j) = if i = j then 1 else 0)
    (u : Derivation ℚ C C) (s : K₀) : u (s : C) = ∑ i, u (t i : C) * (b' i s : C) := by
  obtain ⟨b, hb⟩ := derivation_extension_and_kernel_structure.dual_basis_existence_and_ratio (E := ℚ) (C := K₀) (K := C) ht
  have key : ∀ (D : Derivation ℚ K₀ C) (s : K₀), D s = ∑ i, D (t i) * b i s := by
    intro D s
    let ev : K₀ → (Derivation ℚ K₀ C →ₗ[C] C) := fun s =>
      { toFun := fun D => D s, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hrep : ∀ j, b.repr D j = D (t j) := by
      intro j
      have h := congrArg (ev (t j)) (b.sum_repr D)
      simp only [map_sum, map_smul, ev, LinearMap.coe_mk, AddHom.coe_mk, hb, smul_eq_mul] at h
      simpa using h
    have h := congrArg (ev s) (b.sum_repr D)
    simp only [map_sum, map_smul, ev, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at h
    rw [← h]
    simp [hrep]
  have h_b_coe_eq : ∀ i, ((b' i s : K₀) : C) = b i s := by
    intro i
    have := key ((Algebra.linearMap K₀ C).compDer (b' i)) s
    simp [Derivation.coe_comp, hb'] at this
    simpa using this
  have := key (u.compAlgebraMap K₀) s
  simp only [Derivation.compAlgebraMap_apply] at this
  rw [IntermediateField.algebraMap_apply] at this
  rw [this]
  simp [h_b_coe_eq]

theorem transfer_nonvanishing_derivations (K₀ : IntermediateField ℚ C)
    (hfg : ∃ (m : ℕ) (ξ : Fin m → K₀), IntermediateField.adjoin ℚ (Set.range ξ) = ⊤)
    (hE : ∀ e : E, IsAlgebraic ℚ (algebraMap E C e)) {p m' : ℕ} (V : Fin p → Fin m' → K₀) (z : Fin m' → K₀)
    (kernel_nonzero : ∃ D : Derivation E C C, D ≠ 0)
    (hinj : ∀ D : Derivation E C C, (fun i => ∑ l, (V i l : C) * D (z l : C)) = 0 → D = 0)
    (h_threshold : ∀ D, determinant_height_bound (fun (D : Derivation E C C) i => ∑ l, (V i l : C) * D (z l : C)) D → D = 0) :
    (∃ D : Derivation ℚ K₀ K₀, D ≠ 0) ∧ (∀ D : Derivation ℚ K₀ K₀, (∀ i, ∑ l, V i l * D (z l) = 0) → D = 0) ∧
      ∀ D : Derivation ℚ K₀ K₀, (∀ u : Derivation ℚ K₀ K₀, ∃ s : Derivation ℚ K₀ K₀,
        ∀ i, D (∑ l, V i l * u (z l)) = ∑ l, V i l * s (z l)) → D = 0 := by
  obtain ⟨m, ξ, hξ⟩ := hfg
  obtain ⟨n, t, ht⟩ := derivation_extension_and_kernel_structure.transcendence_basis_exists_from_adjoin_top (E := ℚ) (C := K₀) (K := K₀) hξ
  obtain ⟨b', hb'⟩ := derivation_extension_and_kernel_structure.dual_basis_existence_and_ratio (E := ℚ) (C := K₀) (K := K₀) ht
  have hres : ∀ (u : Derivation E C C) (s : K₀), u (s : C) = ∑ i, u (t i : C) * (b' i s : C) :=
    fun u s => derivation_expansion_dual_basis K₀ ht b' hb' (u.restrictScalars ℚ) s
  have hW : ∀ (Δ : Derivation E C C) (δ : Derivation ℚ K₀ K₀), (∀ s : K₀, Δ (s : C) = (δ s : C)) →
      ∀ i, ∑ l, (V i l : C) * Δ (z l : C) = ((∑ l, V i l * δ (z l) : K₀) : C) := by
    intro Δ δ h i
    push_cast
    exact Finset.sum_congr rfl fun l _ => by rw [h]
  have h_unique : ∀ (u : Derivation E C C) i,
      ∑ l, (V i l : C) * u (z l : C) = ∑ j, u (t j : C) * ((∑ l, V i l * b' j (z l) : K₀) : C) := by
    intro u i
    have h1 : ∀ l, (V i l : C) * u (z l : C) = ∑ j, (V i l : C) * (u (t j : C) * (b' j (z l) : C)) :=
      fun l => by rw [hres u (z l), Finset.mul_sum]
    rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [IntermediateField.coe_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [IntermediateField.coe_mul]; ring
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    push_neg at h
    obtain ⟨D, hD⟩ := kernel_nonzero
    refine hD (hinj D (funext fun i => ?_))
    rw [h_unique]
    simp [h (b' _)]
  · intro δ hδ
    obtain ⟨Δ, hΔ⟩ := lift_derivation_to_base K₀ hE δ
    have h0 : Δ = 0 := hinj Δ (funext fun i => by rw [hW Δ δ hΔ i, hδ i]; simp)
    ext s
    rw [← hΔ, h0]
    simp
  · intro δ hδ
    obtain ⟨Δ, hΔ⟩ := lift_derivation_to_base K₀ hE δ
    choose S hS using fun j => hδ (b' j)
    choose B hB using fun j => lift_derivation_to_base K₀ hE (b' j)
    choose B' hB' using fun j => lift_derivation_to_base K₀ hE (S j)
    have h0 : Δ = 0 := by
      refine h_threshold Δ fun u => ⟨∑ j, (Δ (u (t j : C)) • B j + u (t j : C) • B' j), funext fun i => ?_⟩
      show Δ (∑ l, (V i l : C) * u (z l : C)) =
        ∑ l, (V i l : C) * (∑ j, (Δ (u (t j : C)) • B j + u (t j : C) • B' j)) (z l : C)
      have hR : ∑ l, (V i l : C) * (∑ j, (Δ (u (t j : C)) • B j + u (t j : C) • B' j)) (z l : C) =
          ∑ j, (Δ (u (t j : C)) * ((∑ l, V i l * b' j (z l) : K₀) : C) +
            u (t j : C) * ((∑ l, V i l * S j (z l) : K₀) : C)) := by
        simp_rw [sum_derivations_apply_pointwise_growth_derivations_and_transcendence, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hW _ _ (hB j) i, ← hW _ _ (hB' j) i, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hR, h_unique u i, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, hΔ, hS j i, smul_eq_mul, smul_eq_mul]
      ring
    ext s
    rw [← hΔ, h0]
    simp

end Transfer

theorem main_contradiction_jacobian_criterion_and_field_adjoin_construction (h_lv_zero : algebraic_independent_lower_bound) {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : aeval_scaling_coefficients ρ) (ω : gluing_data_structure_derivation_height_main ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    {E C : Type} [Field E] [Field C] [Algebra k E] [Algebra.IsAlgebraic k E] [Algebra E C] [Algebra k C]
    [IsScalarTower k E C] {o : Fin (r + 1)} {y : Fin (r + 1) → C} (hy : ω.base_point_condition o y) {p : ℕ}
    (lam : Fin p → Fin ω.g → E) (kernel_nonzero : ∃ D : Derivation E C C, D ≠ 0)
    (hinj : ∀ D : Derivation E C C, (fun i => ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o y D) = 0 → D = 0)
    (h_threshold : ∀ D, determinant_height_bound (fun (D : Derivation E C C) i => ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o y D) D → D = 0)
    (F : IntermediateField k E) [FiniteDimensional k F] (hd : specialization_preserves_nonvanishing_and_ideals F y) : False := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap E C).injective
  haveI : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ k E
  have hE : ∀ e : E, IsAlgebraic ℚ (algebraMap E C e) := fun e => (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  let make_tuple := Module.finBasis ℚ k
  let γ₀ : Fin (finrank ℚ k + p * ω.g) → E := Fin.append (fun i => algebraMap k E (make_tuple i))
    fun t => lam (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  let coeff_fn : Fin (finrank ℚ k + p * ω.g) → E := fun j => if γ₀ j = 0 then 1 else γ₀ j
  let γ : Fin (finrank ℚ k + p * ω.g) → C := fun j => algebraMap E C (coeff_fn j)
  have hγ : ∀ j, γ j ≠ 0 := fun j => by
    simp only [γ, coeff_fn, ne_eq, map_eq_zero_iff _ (algebraMap E C).injective]
    split_ifs with h
    · exact one_ne_zero
    · exact h
  have h_card_gamma : ∀ j, IsAlgebraic ℚ (γ j) := fun j => hE _
  have bdd_above_cond : ∀ j, algebraMap E C (γ₀ j) ∈ Algebra.adjoin ℚ (Set.range γ) := by
    intro j
    by_cases h : γ₀ j = 0
    · rw [h, map_zero]; exact zero_mem _
    · exact Algebra.subset_adjoin ⟨j, by simp [γ, coeff_fn, h]⟩
  have is_homogeneous_2 : ∀ i a, algebraMap E C (lam i a) ∈ Algebra.adjoin ℚ (Set.range γ) := by
    intro i a
    have h := bdd_above_cond (Fin.natAdd _ (finProdFinEquiv (i, a)))
    simp only [γ₀, Fin.append_right, Equiv.symm_apply_apply] at h
    exact h
  have hk : ∀ t : k, algebraMap k C t ∈ Algebra.adjoin ℚ (Set.range γ) := by
    intro t
    rw [← make_tuple.sum_repr t, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_rat_smul]
    refine Subalgebra.smul_mem _ ?_ _
    simpa [γ₀, IsScalarTower.algebraMap_apply k E C] using bdd_above_cond (Fin.castAdd _ i)
  have hyo : y o = 1 := hy.2.1
  set K₀ := adjoin_y_gamma y γ with hK₀
  have hGK : Algebra.adjoin ℚ (Set.range γ) ≤ K₀.toSubalgebra :=
    Algebra.adjoin_le (Set.range_subset_iff.2 fun j => gamma_mem_adjoin y γ j)
  have hV : ∀ i l, ∑ a, algebraMap E C (lam i a) * aeval y (ω.c a o l) ∈ K₀ := fun i l =>
    sum_mem fun a _ => mul_mem (hGK (is_homogeneous_2 i a))
      (aeval_in_valuation_subring_mv_poly_coefficient_bounds K₀.toSubalgebra (fun t => hGK (hk t)) (y_mem_adjoin y γ) _)
  let V : Fin p → Fin (r + 1) → K₀ := fun i l => ⟨_, hV i l⟩
  let z : Fin (r + 1) → K₀ := fun l => ⟨y l, y_mem_adjoin y γ l⟩
  have hz_2 : ∀ D : Derivation E C C,
      (fun i => ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o y D) = fun i => ∑ l, (V i l : C) * D (z l : C) := by
    intro D
    funext i
    simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Algebra.smul_def, Finset.mul_sum, V, z, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  have hfg : ∃ (m : ℕ) (ξ : Fin m → K₀), IntermediateField.adjoin ℚ (Set.range ξ) = ⊤ :=
    ⟨_, _, adjoin_is_top_jacobian_criterion_and_field_adjoin_construction γ hyo⟩
  obtain ⟨h_t0_bound, hn_second_component, h_triple⟩ := transfer_nonvanishing_derivations K₀ hfg hE V z kernel_nonzero
    (fun D hD => hinj D (by rw [hz_2]; exact hD)) (fun D hD => h_threshold D (by rw [funext hz_2]; exact hD))
  have hK : (⊤ : IntermediateField ℚ K₀).FG := by
    obtain ⟨m, ξ, hξ⟩ := hfg
    exact ⟨Finset.univ.image ξ, by simpa using hξ⟩
  obtain ⟨n, shift_deriv, J, hn, -, hind⟩ := jacobian_criterion_algebraic_independence_jacobian_criterion_and_field_adjoin_construction hK V z h_t0_bound hn_second_component h_triple
  refine algebraic_independence_contradiction h_lv_zero (shifted_pair y γ o hyo hγ shift_deriv) hn (fun _ => ⟨rfl, rfl⟩)
    (fun s => (Matrix.of fun i j => ∑ l, V (J s i) l * shift_deriv j (z l)).det) (fun s => ?_) hind ?_
  · refine pair_det_congruence (shifted_pair y γ o hyo hγ shift_deriv) 
      (fun (i : Fin n) (D : Derivation ℚ K₀ K₀) => ∑ l, V (J s i) l * D (z l)) fun b q i => ?_
    obtain ⟨h_continuous, c, hc0, hc⟩ := gamma_and_y_in_subalgebra hyo hγ h_card_gamma b
    have h_continuous_on_2 : Algebra.adjoin ℚ (Set.range γ) ≤ away_ring_ideal_sheaf_smooth_resolution y γ o b :=
      Algebra.adjoin_le (Set.range_subset_iff.2 h_continuous)
    have hsK : ∀ l, y l / y c ∈ K₀ := fun l =>
      div_mem (y_mem_adjoin y γ l) (y_mem_adjoin y γ c)
    have h_transform_set : ∀ l, ∑ a, algebraMap E C (lam (J s i) a) * aeval (fun j => y j / y c) (ω.c a c l) ∈
        away_ring_ideal_sheaf_smooth_resolution y γ o b := fun l =>
      sum_mem fun a _ => mul_mem (h_continuous_on_2 (is_homogeneous_2 _ a)) (aeval_in_valuation_subring_mv_poly_coefficient_bounds _ (fun t => h_continuous_on_2 (hk t)) hc _)
    have hRK : ∀ l, ∑ a, algebraMap E C (lam (J s i) a) * aeval (fun j => y j / y c) (ω.c a c l) ∈ K₀ :=
      fun l => sum_mem fun a _ => mul_mem (hGK (is_homogeneous_2 _ a)) (aeval_in_valuation_subring_mv_poly_coefficient_bounds K₀.toSubalgebra (fun t => hGK (hk t)) hsK _)
    refine ⟨r + 1, fun l => ⟨_, hRK l⟩, fun l => ⟨_, hsK l⟩, fun l => ⟨1, ?_, ?_⟩,
      fun l => (pair_membership_iff_subalgebra hyo hγ shift_deriv b ⟨_, hsK l⟩).2 (hc l), fun D => ?_⟩
    · exact (Ideal.ne_top_iff_one _).1 q.isPrime.ne_top
    · exact mul_mem (Subtype.mem _) ((pair_membership_iff_subalgebra hyo hγ shift_deriv b ⟨_, hRK l⟩).2 (h_transform_set l))
    · obtain ⟨D', rfl⟩ : ∃ D' : Derivation ℚ K₀ K₀, D' = D := ⟨D, rfl⟩
      obtain ⟨Δ, hΔ⟩ := lift_derivation_to_base K₀ hE D'
      apply Subtype.val_injective
      have h1 := congrFun (hz_2 Δ) (J s i)
      have h2 : ∀ a, ω.gen_element_of_index_schanuel_main_existence a o y Δ = ∑ l, aeval (fun j => y j / y c) (ω.c a c l) * Δ (y l / y c) := by
        intro a
        have := gluing_data_structure_derivation_height_main.derivation_explicit_sum_formula hρ hy hc0 a (Δ.restrictScalars k)
        simpa [hΛ c, Derivation.coe_restrictScalars] using this
      show ((∑ l, V (J s i) l * D' (z l) : K₀) : C) =
        ((∑ l, (⟨_, hRK l⟩ : K₀) * D' ⟨y l / y c, hsK l⟩ : K₀) : C)
      simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, ← hΔ]
      rw [← h1]
      simp only [Algebra.smul_def, h2, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  · refine number_field_embedding_existence_jacobian_criterion_and_field_adjoin_construction F y hd coeff_fn (adjoin_y_gamma y γ).val.toRingHom fun t => ?_
    obtain ⟨t, rfl⟩ : ∃ t' : K₀, t' = t := ⟨t, rfl⟩
    have ht : (t : C) ∈ IntermediateField.adjoin ℚ (Set.range (Sum.elim y γ)) := t.2
    rw [IntermediateField.mem_adjoin_iff_div] at ht
    obtain ⟨a, ha, b, hb, hab⟩ := ht
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 ha
    obtain ⟨Q, rfl⟩ := (AlgHom.mem_range _).1 hb
    by_cases hQ : aeval (Sum.elim y γ) Q = 0
    · refine ⟨0, 1, by simp, ?_⟩
      change (t : C) * _ = _
      rw [hab, hQ]
      simp
    · exact ⟨P, Q, hQ, by change (t : C) * _ = _; rw [hab]; exact div_mul_cancel₀ _ hQ⟩

end jacobian_criterion_and_field_adjoin_construction

theorem no_intermediate_field_from_hypothesis_derivation_height_main_3 : jacobian_criterion_and_field_adjoin_construction := by
  intro h_lv_zero k _ _ r ι ρ hρ ω hΛ E C _ _ _ _ _ _ _ o y hy p lam w kernel_nonzero hinj h_threshold F hF hd
  exact jacobian_criterion_and_field_adjoin_construction.main_contradiction_jacobian_criterion_and_field_adjoin_construction h_lv_zero hρ ω hΛ hy lam kernel_nonzero hinj h_threshold F hd

end valuation_height_bounds_4.derivation_height_main
