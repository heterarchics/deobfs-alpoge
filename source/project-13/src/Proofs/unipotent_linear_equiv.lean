import Proofs.witt_vector_fundamentals

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

theorem modular_system_solvability_result : modular_system_solvability_prop := by
  intro p _ _ m A _ _ Z morphism_evaluation_at_points
  have names : probabilistic_independence_bounds.uniform_random_variable fun ω k =>
      teichmuller_rep_eval (Function.Embedding.refl ℕ) (single_finsupp_probabilistic_independence_bounds (decode_node A k) : finsupp_zmod_p_pow p m) ω :=
    probabilistic_independence_bounds.index_pairing_independence.lifted_eval_independent_family (Function.Embedding.refl ℕ) (1 : transfer_structure_congruence p m) (decode_node A)
  obtain ⟨g, hg⟩ := probabilistic_independence_bounds.conj' names.1 morphism_evaluation_at_points.1
      (probabilistic_independence_bounds.independent_family_measure.sigma_finite_independence_unique names morphism_evaluation_at_points)
  have ex : ∃ g : exists_renaming_subgroup, ∀ k, loc_rename g (teichmuller_rep_eval (Function.Embedding.refl ℕ)
      (single_finsupp_probabilistic_independence_bounds (decode_node A k) : finsupp_zmod_p_pow p m)) = Z k :=
    ⟨g, fun k => funext fun ω => congrFun (congrFun hg ω) k⟩
  intro k
  unfold module_action_property
  simp only [ex, ↓reduceDIte]
  exact ex.choose_spec k

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

section

open scoped BigOperators
open Filter
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant.probabilistic_independence_bounds (eventually_stabilizing_equiv uniform_random_variable product_finite_type transfer_structure_congruence single_finsupp_probabilistic_independence_bounds finsupp_zmod_p_pow)

namespace unipotent_linear_equiv

variable {R : Type} [CommRing R] {A : Type} [Fintype A]

def unipotent_linear_map (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  LinearMap.id + ∑ k, (f k).smulRight (a k)

theorem unipotent_linear_map_apply (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) :
    unipotent_linear_map a f x = x + ∑ k, f k x • a k := by
  simp [unipotent_linear_map]

theorem dual_pairing_additive_unipotent_linear_equiv_2 {a b : A → (ℕ →₀ R)} {f : A → Module.Dual R (ℕ →₀ R)}
    (h : ∀ j k, f j (b k) = 0)
    (x : ℕ →₀ R) : unipotent_linear_map a f (unipotent_linear_map b f x) = unipotent_linear_map (a + b) f x := by
  simp only [unipotent_linear_map_apply, map_add, map_sum, map_smul, h, zero_smul, Finset.sum_const_zero,
      add_zero, Pi.add_apply,
    smul_add, Finset.sum_add_distrib]
  abel

theorem unipotent_map_zero_is_identity (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) : unipotent_linear_map 0 f x = x := by
  simp [unipotent_linear_map_apply]

def shear_map (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0) :
    (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) :=
  LinearEquiv.ofLinearMap (unipotent_linear_map a f) (unipotent_linear_map (-a) f)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, dual_pairing_additive_unipotent_linear_equiv_2 (fun j k => by simp [h]), add_neg_cancel,
          unipotent_map_zero_is_identity]; rfl)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, dual_pairing_additive_unipotent_linear_equiv_2 h, neg_add_cancel, unipotent_map_zero_is_identity]; rfl)

def unipotent_equiv_with_finiteness (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) : eventually_stabilizing_equiv R :=
  ⟨shear_map a f h, hf.mono fun n hn => by simp [shear_map, unipotent_linear_map_apply, hn]⟩

theorem unipotent_equiv_apply_formula (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (x : ℕ →₀ R) :
    (unipotent_equiv_with_finiteness a f h hf).1 x = x + ∑ k, f k x • a k :=
  unipotent_linear_map_apply a f x

theorem unipotent_equiv_preserves_zero_coefficient (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (ha : ∀ k, a k 0 = 0) (x : ℕ →₀ R) :
    (unipotent_equiv_with_finiteness a f h hf).1 x 0 = x 0 := by
  rw [unipotent_equiv_apply_formula]
  simp [ha]

theorem exists_disjoint_surjective_is [DecidableEq A] (v : A → (ℕ →₀ R)) (ψ : A → Module.Dual R (ℕ →₀ R)) (c : A → ℕ)
    (hc : Function.Injective c) (hc0 : ∀ k, c k ≠ 0) (cons_le_sum_pairs : ∀ k, v k 0 = 0)
    (psi_zero_eq : ∀ j, ψ j (Finsupp.single 0 1) = 0) (hvc : ∀ j k, v j (c k) = 0)
    (h_compact_support : ∀ j k, ψ j (Finsupp.single (c k) 1) = 0) (hd : ∀ j k, ψ j (v k) = if j = k then 1 else 0)
    (hfin : ∀ᶠ n in atTop, ∀ k, ψ k (Finsupp.single n 1) = 0) :
    ∃ g : eventually_stabilizing_equiv R, (∀ x, g.1 x 0 = x 0) ∧ g.1 (Finsupp.single 0 1) = Finsupp.single 0 1 ∧
      ∀ k, g.1 (Finsupp.single (c k) 1) = v k := by
  let f : A → Module.Dual R (ℕ →₀ R) := fun k => Finsupp.lapply (c k)
  have h1 : ∀ j k, f j (v k) = 0 := fun j k => by simp [f, hvc]
  have hf1 : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0 :=
    eventually_all.2 fun k => (eventually_ne_atTop (c k)).mono fun n hn => by
      simp [f, Ne.symm hn]
  have h2 : ∀ j k, ψ j ((fun k => -Finsupp.single (c k) (1 : R)) k) = 0 := fun j k => by simp [h_compact_support]
  let E₁ := unipotent_equiv_with_finiteness v f h1 hf1
  let E₂ := unipotent_equiv_with_finiteness (fun k => -Finsupp.single (c k) (1 : R)) ψ h2 hfin
  have hmul : ∀ x, (E₂ * E₁).1 x = E₂.1 (E₁.1 x) := fun x => rfl
  refine ⟨E₂ * E₁, fun x => ?_, ?_, fun k => ?_⟩
  · rw [hmul, unipotent_equiv_preserves_zero_coefficient _ _ _ _ (fun k => by simp [hc0 k]),
      unipotent_equiv_preserves_zero_coefficient _ _ _ _ cons_le_sum_pairs]
  · rw [hmul, unipotent_equiv_apply_formula, unipotent_equiv_apply_formula]
    simp [f, psi_zero_eq, hc0]
  · rw [hmul, unipotent_equiv_apply_formula, unipotent_equiv_apply_formula]
    simp [f, Finsupp.single_apply, hc.eq_iff, h_compact_support, hd]

theorem surjective_onto_element {Γ : Type} [Fintype Γ] {E : product_finite_type → Γ} (h : uniform_random_variable E) (c : Γ) : ∃ ω,
    E ω = c := by
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  have hs : {ω | E ω = c} = ∅ := Set.eq_empty_of_forall_notMem fun ω => kernel_nonzero ω
  have hpos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨c⟩)
  have h2 := h.2 c
  simp only [entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x, hs, MeasureTheory.measureReal_empty] at h2
  exact one_div_ne_zero hpos.ne' h2.symm

theorem index_positive_and_bounded (A : Type) [Fintype A] (k : A) : 0 < decode_node A k ∧ decode_node A k ≤
    Fintype.card A := by
  have := (Fintype.equivFin A k).isLt
  change 0 < (Fintype.equivFin A k : ℕ) + 1 ∧ (Fintype.equivFin A k : ℕ) + 1 ≤ Fintype.card A
  omega

theorem hyp_membership_zero_coordinate {p m : ℕ} (x : finsupp_zmod_p_pow p m) : x ∈ entropy_decomposition_determinant.module_map_teichmuller.hyp (1 : transfer_structure_congruence p m) 0 ↔ x 0 = 0 := by
  have : entropy_decomposition_determinant.module_map_teichmuller.hyp (1 : transfer_structure_congruence p m) 0 = Finsupp.supported _ _ ({0}ᶜ : Set ℕ) := by
    rw [Finsupp.supported_eq_span_single]
    rfl
  rw [this, Finsupp.mem_supported]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff,
      Set.mem_singleton_iff]
  exact ⟨fun h => by_contra fun h0 => h 0 h0 rfl, fun h0 l hl h_last_bound => hl (h_last_bound ▸ h0)⟩

end unipotent_linear_equiv

theorem matrix_linear_combination_prop_result : unipotent_linear_equiv := by
  intro p _ m A A' _ _ _ _ Z L _ h_intro_7
  classical
  have hy : ∀ j : A, ∃ y : A' → ZMod (p ^ (m + 1)),
      ∀ k, ∑ β, (L k β : ZMod (p ^ (m + 1))) * y β = if k = j then 1 else 0 := fun j => by
    obtain ⟨ω, hω⟩ := unipotent_linear_equiv.surjective_onto_element h_intro_7 (fun k => if k = j then 1 else 0)
    exact ⟨fun β => Z β ω, fun k => congrFun hω k⟩
  choose y hy using hy
  let c : A → ℕ := fun k => decode_node A k + (Fintype.card A + Fintype.card A')
  have hc : Function.Injective c := fun a b h => (decode_node A).injective (by simpa [c] using h)
  have hA := unipotent_linear_equiv.index_positive_and_bounded A
  have hA' := unipotent_linear_equiv.index_positive_and_bounded A'
  have hermitian_matrix_eq : ∀ j k, decode_node A j ≠ c k := fun j k => by
    obtain ⟨-, h⟩ := hA j; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  have decode_ne_c : ∀ β k, decode_node A' β ≠ c k := fun β k => by
    obtain ⟨-, h⟩ := hA' β; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  obtain ⟨S, hS0, h_house_bound_8, hS⟩ := unipotent_linear_equiv.exists_disjoint_surjective_is (R := ZMod (p ^ (m + 1)))
    (fun k => Finsupp.single (decode_node A k) 1) (fun j => Finsupp.lapply (decode_node A j)) c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => by simp [(hA k).1.ne'])
    (fun j => by simp [(hA j).1.ne]) (fun j k => by simp [hermitian_matrix_eq j k])
        (fun j k => by simp [Ne.symm (hermitian_matrix_eq j k)])
    (fun j k => by simp [Finsupp.single_apply, (decode_node A).injective.eq_iff, eq_comm])
    ((eventually_gt_atTop (Fintype.card A)).mono fun n hn k => by
      obtain ⟨-, h⟩ := hA k; simp [Finsupp.single_apply]; omega)
  let v : A → (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun k => ∑ β, (L k β : ZMod (p ^ (m + 1))) • Finsupp.single (decode_node A' β) 1
  let ψ : A → Module.Dual (ZMod (p ^ (m + 1))) (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun j => ∑ β, y j β • Finsupp.lapply (decode_node A' β)
  have boolean_component_weight : ∀ k l, (∀ β, decode_node A' β ≠ l) → v k l = 0 := fun k l hl => by
    simp [v, hl]
  have hψ : ∀ j x, ψ j x = ∑ β, y j β * x (decode_node A' β) := fun j x => by simp [ψ]
  have v_none_eq_x : ∀ k β, v k (decode_node A' β) = L k β := fun k β => by
    simp [v, Finsupp.single_apply, (decode_node A').injective.eq_iff]
  have h_decode_nonzero : ∀ β, decode_node A' β ≠ 0 := fun β => (hA' β).1.ne'
  obtain ⟨T, valuation_subring_integral_2, h_one_le_t_pow, hT⟩ := unipotent_linear_equiv.exists_disjoint_surjective_is v ψ c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => boolean_component_weight k 0 h_decode_nonzero)
    (fun j => by simp [hψ, h_decode_nonzero])
    (fun j k => boolean_component_weight j _ fun β => decode_ne_c β k)
    (fun j k => by simp [hψ, fun β => Ne.symm (decode_ne_c β k)])
    (fun j k => by
      rw [hψ]
      simp only [v_none_eq_x, mul_comm (y j _)]
      rw [hy j k]
      by_cases h : j = k
      · subst h; simp
      · simp [h, Ne.symm h])
    ((eventually_gt_atTop (Fintype.card A')).mono fun n hn k => by
      have : ∀ β, n ≠ decode_node A' β := fun β => by obtain ⟨-, h⟩ := hA' β; omega
      simp [hψ, this])
  have term_nkyszu : ∀ k, S.1.symm (Finsupp.single (decode_node A k) 1) = Finsupp.single (c k) 1 := fun k =>
    (LinearEquiv.symm_apply_eq _).2 (hS k).symm
  have h_symm_zero : ∀ x, S.1.symm x 0 = x 0 := fun x => by
    conv_rhs => rw [← LinearEquiv.apply_symm_apply S.1 x]
    exact (hS0 _).symm
  have hg : ∀ x, (T * S⁻¹).1 x = T.1 (S.1.symm x) := fun x => rfl
  have hg0 : ∀ x, (T * S⁻¹).1 x 0 = x 0 := fun x => by rw [hg, valuation_subring_integral_2, h_symm_zero]
  refine ⟨T * S⁻¹, ?_, ?_, fun k => ?_⟩
  · refine (hg _).trans ?_
    rw [(LinearEquiv.symm_apply_eq _).2 h_house_bound_8.symm, h_one_le_t_pow]
  · ext x
    simp only [entropy_decomposition_determinant.module_map_teichmuller.map_scalar_mult, Submodule.mem_map, unipotent_linear_equiv.hyp_membership_zero_coordinate]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hg0 z).trans hz
    · intro hx
      refine ⟨(T * S⁻¹).1.symm x, ?_, LinearEquiv.apply_symm_apply (T * S⁻¹).1 x⟩
      rw [← hg0, LinearEquiv.apply_symm_apply]
      exact hx
  · refine (hg _).trans ?_
    rw [term_nkyszu, hT]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.probabilistic_independence_bounds

namespace cone_relation_decomposition

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_function_structure D)
  {γ : ℝ → ℝ≥0} {n : ℕ}

theorem shift_rearrange {E E' : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable (shifted_pair E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.def_dense_subspace_set n E) x) (hx' : Cone (S.def_dense_subspace_set n E) x') (hy : Cone (S.def_dense_subspace_set n E') y)
    (hy' : Cone (S.def_dense_subspace_set n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  have sub := (S.cone_nonempty_and_properties h₁).2
  have sub' := (S.cone_nonempty_and_properties h₂).2
  exact (pythagorean_independent_families ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

theorem shift_additive_bounds (hγ : approximation_transfer_3 p γ) {κ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : cone_pairing_decomposition.approx_condition_A κ (S.span_single γ n a) (S.span_single γ n b))
    (s' : cone_pairing_decomposition.approx_condition_A κ (S.span_single γ n a') (S.span_single γ n b')) :
    cone_pairing_decomposition.approx_condition_A κ (S.span_single γ n (a + a')) (S.span_single γ n (b + b')) := fun E E' hE => by
  have h_k_exists := cone_pairing_decomposition.independent_add_multiple hE κ
  obtain ⟨h₁, h₂, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  have h₃ := (indep_pair_iff_probabilistic_independence_bounds_2.1 h_k_exists).1
  have m := fun {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) => S.weighted_cone_sum_is_cone_element hγ hE
  rw [S.weighted_cone_sum_additive hγ h₃, S.weighted_cone_sum_additive hγ h₁, S.weighted_cone_sum_additive hγ h₂,
      shift_rearrange S h_k_exists (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    shift_rearrange S hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem convolution_shift_bound (hγ : approximation_transfer_3 p γ) (i : ℕ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ k, tag_of a (k + i) ≤ tag_of b k) :
    cone_pairing_decomposition.approx_condition_A ((p : ZMod (p ^ n)) ^ i * χ) (S.span_single γ n a) (S.span_single γ n b) := by
  have single : ∀ (j : Fin n) t E, uniform_random_variable E →
      S.span_single γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E =
          t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.weighted_cone_sum_single_support hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine cone_pairing_decomposition.tail_sum_induction (ι := Unit) i
    (P := fun A B => cone_pairing_decomposition.approx_condition_A ((p : ZMod (p ^ n)) ^ i * χ) (S.span_single γ n fun k => A ((), k))
      (S.span_single γ n fun k => B ((), k)))
    (fun A B A' B' s s' => shift_additive_bounds S hγ s s') (fun B E E' _ => ?_) (fun _ j t hj => ?_)
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ k => hab k
  · exact congrArg (· ⊞₂ _) ((S.weighted_cone_sum_zero_coeff γ _).trans (S.weighted_cone_sum_zero_coeff γ _).symm)
  · have gen := (S.gauss_lemma_power_times_chi hγ j.2 (Nat.zero_le n) (by omega : (j : ℕ) + 1 ≤ 0 + i) χ).smul t
    refine gen.congr (single j t) fun E hE => ?_
    rw [S.S_G_at_zero_is_zero hγ hE]
    exact (S.weighted_cone_sum_zero_coeff γ E).trans (normed_smul_metric_space.norm_smul_zero t).symm
  · exact ((S.gauss_lemma_power_times_chi hγ j.2 j'.2 (by omega) χ).smul t).congr (single j t) (single j' t)

theorem weighted_sum_split_two (hγ : approximation_transfer_3 p γ) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → product_finite_type → ZMod (p ^ n)}
    (hE : uniform_random_variable fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.weighted_sum_of_generators γ n E a = (S.span_single γ n (fun j => a (α, j)) (E α) ⊞₂ S.span_single γ n (fun j => a (β, j))
        (E β)) ⊞₂
      box_finset_sum ((Finset.univ.erase α).erase β) fun δ => S.span_single γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.cone_separation_existence hE
  flat.finsum_fin_two (u := fun δ => S.span_single γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.weighted_cone_sum_is_cone_element hγ ((indep_pi_family_iff.1 hE).1 δ) _)

end cone_relation_decomposition

theorem row_operation_invariance_holds : cone_relation_decomposition := by
  intro p _ _ W _ D S U lam m hU hI _ σ _ _ E a α γ i χ e hE hl
  have hγ := integrable_indicator_set (p := p) hU.measurableSet hI
  have injective_update : uniform_random_variable fun ω δ => Function.update E α
      (fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) δ ω := by
    simpa using cone_pairing_decomposition.linear_combination_preserves_property_cone_pairing_decomposition hE e 1 ((p : ZMod (p ^ (m + 1))) ^ i * χ)
  rw [cone_relation_decomposition.weighted_sum_split_two S hγ injective_update e, cone_relation_decomposition.weighted_sum_split_two S hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, cone_relation_decomposition.convolution_shift_bound S hγ i χ hl _ _ (cone_pairing_decomposition.pair_independent hE e)]
  refine congrArg _ (finsum_congr_probabilistic_independence_bounds fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller

namespace witt_vector_coeff

variable {p : ℕ} [Fact p.Prime]

theorem coeff_expansion_as_sum {A : Type} [Fintype A] (r : A → witt_vector_over_Zp p) (l : ℕ) :
    finsupp_sum_from_function r l = ∑ k, if decode_node A k = l then r k else 0 := by
  unfold finsupp_sum_from_function
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply]

theorem finsum_zero_eq_zero {A : Type} [Fintype A] (r : A → witt_vector_over_Zp p) : finsupp_sum_from_function r 0 = 0 := by
  rw [coeff_expansion_as_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : decode_node A k ≠ 0 := by simp [decode_node]
  simp [this]

theorem reindex_at_position {A : Type} [Fintype A] (r : A → witt_vector_over_Zp p) (k : A) : finsupp_sum_from_function r (decode_node A k) =
    r k := by
  rw [coeff_expansion_as_sum, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [(decode_node A).injective.ne hb]
  · simp

theorem coeff_congruence_mod_pow {A : Type} [Fintype A] (n : ℕ) (r r' : A → witt_vector_over_Zp p)
    (h : ∀ k, (p : witt_vector_over_Zp p) ^ n ∣ r k - r' k) : (finsupp_sum_from_function r).sub_module_monotone_structure n (finsupp_sum_from_function r') := by
  intro l
  rw [coeff_expansion_as_sum, coeff_expansion_as_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  split_ifs
  · exact h k
  · simp

theorem matrix_row_property {A σ : Type} [Fintype A] {w : Matrix σ A (witt_vector_over_Zp p)} (hw : matrix_submodule_retraction w)
    (α : σ) :
    (finsupp_sum_from_function (w α)).witt_vector_is_unit_coeff := by
  have kernel_nonzero : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ := Function.ne_iff.mp kernel_nonzero
  exact ⟨decode_node A l, by rw [reindex_at_position]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end witt_vector_coeff

open witt_vector_coeff in
theorem main_result_20 : witt_vector_coeff := by
  intro p _ _ _ _ _ S U lam m _ _ _ R A σ _ _ _ Z w w' a _ hw hc
  have has_deriv_at_smul_single : ∀ α (j : Fin (m + 1)), R.Λ.line (finsupp_sum_from_function (w α)) ((j : ℕ) + 1) =
      R.Λ.line (finsupp_sum_from_function (w' α)) ((j : ℕ) + 1) := fun α j =>
    R.Λ.congr _ _ _ (finsum_zero_eq_zero _) (finsum_zero_eq_zero _) (matrix_row_property hw α) (by omega)
      (coeff_congruence_mod_pow _ _ _ (hc α))
  unfold evaluate_operator_expansion
  simp only [has_deriv_at_smul_single]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace scalar_compatibility_prop

variable {p : ℕ} [Fact p.Prime]

theorem rename_mul {Γ : Type} (a b : exists_renaming_subgroup) (Z : product_finite_type → Γ) : loc_rename (a * b) Z = loc_rename a (loc_rename b Z) :=
  rfl

theorem one_scalar_witt_vector_identity {m : ℕ} (v : witt_vector_finsupp p) : apply_g_to_sum (1 : transfer_structure_congruence p m) v = v := by
  have one : (((1 : ZMod (p ^ (m + 1))).val : ℕ) : witt_vector_over_Zp p) = 1 := by
    have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one, Nat.cast_one]
  unfold apply_g_to_sum
  conv_rhs => rw [← Finsupp.sum_single v]
  refine Finsupp.sum_congr fun l _ => ?_
  ext k
  simp [witt_vector_of_poly, single_finsupp_probabilistic_independence_bounds, Finsupp.single_apply, -ZMod.natCast_val, one]

theorem finsum_zero_eq_zero {A : Type} [Fintype A] (r : A → witt_vector_over_Zp p) : finsupp_sum_from_function r 0 = 0 := by
  simp [finsupp_sum_from_function, Finsupp.finsetSum_apply, decode_node]

theorem reindex_at_position {A : Type} [Fintype A] (r : A → witt_vector_over_Zp p) (k : A) : finsupp_sum_from_function r (decode_node A k) =
    r k := by
  simp only [finsupp_sum_from_function, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right ((decode_node A).injective.ne hb)) (by simp),
      ite_eq_left rfl]

theorem nonzero_eval_implies_exists_k {A : Type} [Fintype A] (r : A → witt_vector_over_Zp p) (l : ℕ)
    (h : finsupp_sum_from_function r l ≠ 0) :
    ∃ k, decode_node A k = l := by
  by_contra hl
  push Not at hl
  apply h
  simp [finsupp_sum_from_function, Finsupp.finsetSum_apply, hl]

theorem matrix_row_property {A σ : Type} [Fintype A] {w : Matrix σ A (witt_vector_over_Zp p)} (hw : matrix_submodule_retraction w)
    (α : σ) :
    (finsupp_sum_from_function (w α)).witt_vector_is_unit_coeff := by
  have kernel_nonzero : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ : ∃ l, (w α l).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact kernel_nonzero (funext h)
  exact ⟨decode_node A l, by rw [reindex_at_position]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end scalar_compatibility_prop

open scalar_compatibility_prop in
theorem scalar_compatibility_holds : scalar_compatibility_prop := by
  intro hC hM p _ _ W _ D S U lam m hU hUI h_theta_param R A σ _ _ _ Z w a g morphism_evaluation_at_points hw
  have hZ' : uniform_random_variable (fun ω α => loc_rename g (fun ω α => Z α ω) ω α) := morphism_evaluation_at_points.loc_rename g
  have line : ∀ α (j : Fin (m + 1)), (g * module_action_property m Z) • map_field_element R.hφ
      (R.Λ.line (finsupp_sum_from_function (w α)) ((j : ℕ) + 1)) =
      module_action_property m (fun α => loc_rename g (Z α)) • map_field_element R.hφ (R.Λ.line (finsupp_sum_from_function (w α)) ((j : ℕ) + 1)) := by
    intro α j
    have key := hM p W D S U lam m hU hUI h_theta_param R (module_action_property m fun α => loc_rename g (Z α)) (g * module_action_property m Z) 1
        (finsupp_sum_from_function (w α))
      ((j : ℕ) + 1) (finsum_zero_eq_zero _) (matrix_row_property hw α) (by omega) rfl (one_smul_2 _) (by
        intro l hl
        obtain ⟨k, rfl⟩ := nonzero_eval_implies_exists_k _ l hl
        rw [rename_mul, hC p m Z morphism_evaluation_at_points k]
        exact (hC p m (fun α => loc_rename g (Z α)) hZ' k).symm)
    rwa [one_scalar_witt_vector_identity] at key
  unfold evaluate_operator_expansion
  rw [smul_smul, probabilistic_independence_bounds.smul_finsum_x, probabilistic_independence_bounds.smul_finsum_x]
  congr 1
  funext α
  rw [probabilistic_independence_bounds.smul_finsum_x, probabilistic_independence_bounds.smul_finsum_x]
  congr 1
  funext j
  rw [smul_comm (g * module_action_property m Z), smul_comm (module_action_property m _), line α j]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end
