import Proofs.root_ball_complement_topology

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.punctured_disk_root_topology
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r : ℝ}

theorem nth_roots_finset_card_punctured_disk_root_topology {e : ℕ} (he : 0 < e) {t : ℂ} (ht : t ≠ 0) : (Polynomial.nthRootsFinset e t).card = e := by
  have hζ := Complex.isPrimitiveRoot_exp e he.ne'
  rw [Polynomial.nthRootsFinset_def, Multiset.toFinset_card_of_nodup (hζ.nthRoots_nodup ht), hζ.card_nthRoots,
    ite_eq_left (IsAlgClosed.exists_pow_nat_eq t he)]

private theorem root_separation (h : C.chart_parametrization_condition β e σ r) {b u v : ℂ} (hb : MvPolynomial.eval (fun _ => b) C.Δ = 0)
    (h_u0_le_u : u ≠ 0) (hu : ‖u‖ < r) (fatou_component : ‖v‖ < r) : u⁻¹ ≠ b + v := fun huv => by
  have h1 : r⁻¹ < ‖u⁻¹‖ := by
    rw [norm_inv]
    exact inv_strictAnti₀ (norm_pos_iff.2 h_u0_le_u) hu
  rw [huv] at h1
  linarith [(h.2.1 b hb).1, norm_add_le b v]

private theorem root_uniqueness (h : C.chart_parametrization_condition β e σ r) {b c u v : ℂ} (hb : MvPolynomial.eval (fun _ => b) C.Δ = 0)
    (hc : MvPolynomial.eval (fun _ => c) C.Δ = 0) (hu : ‖u‖ < r) (fatou_component : ‖v‖ < r) (huv : b + u = c + v) : c = b := by
  by_contra kernel_nonzero
  have h1 := (h.2.1 b hb).2 c hc kernel_nonzero
  rw [show c - b = u - v by linear_combination -huv] at h1
  linarith [norm_sub_le u v]

theorem root_membership_iff (h : C.chart_parametrization_condition β e σ r) {b : Option ℂ}
    (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) {t : ℂ} (ht : t ∈ punctured_disk 1 r) (i : Fin k)
    (s : ℂ) : s ∈ punctured_disk (e i) r ∧ branch_map (β i) (e i) s = branch_map b 1 t ↔ β i = b ∧ s ^ e i = t := by
  obtain ⟨he, hβ, -⟩ := h.2.2.1 i
  have ht' : ‖t‖ < r := by simpa using ht.2
  constructor
  · rintro ⟨⟨hs₀, hs⟩, hst⟩
    rw [← norm_pow] at hs
    rcases hi : β i with _ | c <;> rcases b with _ | b <;>
      simp only [hi, branch_map, Option.elim, pow_one] at hst
    · exact ⟨rfl, inv_injective hst⟩
    · exact absurd hst (root_separation h (hb b rfl) (pow_ne_zero _ hs₀) hs ht')
    · exact absurd hst.symm (root_separation h (hβ c hi) ht.1 ht' hs)
    · obtain rfl := root_uniqueness h (hβ c hi) (hb b rfl) hs ht' hst
      exact ⟨rfl, add_left_cancel hst⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨fun hs => ht.1 (by rw [hs, zero_pow he.ne']), by rwa [← norm_pow]⟩, by simp only [branch_map, pow_one]⟩

theorem finsum_roots_decomposition {M : Type} [AddCommMonoid M] (h : C.chart_parametrization_condition β e σ r) {b : Option ℂ}
    (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) {t : ℂ} (ht : t ∈ punctured_disk 1 r) (F : X → M) :
    ∑ᶠ x ∈ C.fiber_of_p (fun _ => branch_map b 1 t), F x =
      ∑ i with β i = b, ∑ s ∈ Polynomial.nthRootsFinset (e i) t, F (σ i s) := by
  have ht' : ‖t‖ < r := by simpa using ht.2
  have hz : branch_map b 1 t ∈ complement_of_roots_and_ball_union C.Δ r := by
    rcases b with _ | b
    · refine Or.inl ?_
      simp only [branch_map, Option.elim, pow_one, norm_inv]
      exact inv_strictAnti₀ (norm_pos_iff.2 ht.1) ht'
    · exact Or.inr ⟨b, hb b rfl, by simpa [branch_map] using ht'⟩
  set A : Finset (Fin k × ℂ) := (Finset.univ.filter (β · = b)).biUnion fun i =>
    (Polynomial.nthRootsFinset (e i) t).image (Prod.mk i) with hA
  have hmem : ∀ w, w ∈ A ↔ w.1 ∈ Finset.univ.filter (β · = b) ∧ w.2 ∈ Polynomial.nthRootsFinset (e w.1) t := by
    rintro ⟨i, s⟩
    simp only [hA, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    exact ⟨by rintro ⟨_, hi, _, hs, rfl, rfl⟩; exact ⟨hi, hs⟩, fun ⟨hi, hs⟩ => ⟨i, hi, s, hs, rfl, rfl⟩⟩
  have h_set_eq_singleton : {w : Fin k × ℂ | w.2 ∈ punctured_disk (e w.1) r ∧ branch_map (β w.1) (e w.1) w.2 = branch_map b 1 t} = A := by
    ext w
    simp only [mem_ofPred_eq, root_membership_iff h hb ht, Finset.mem_coe, hmem, Finset.mem_filter, Finset.mem_univ,
      true_and, Polynomial.mem_nthRootsFinset (h.2.2.1 w.1).1]
  rw [← finsum_mem_eq_of_bijOn (f := fun w : Fin k × ℂ => F (σ w.1 w.2)) _ (bijection_on_fiber_product h h.1 le_rfl hz)
    fun _ _ => rfl, h_set_eq_singleton, finsum_mem_coe_finset]
  exact Finset.sum_finset_product' A _ _ hmem (f := fun i s => F (σ i s))

theorem degree_sum_equals_total (sh : covering_basic_properties) (hC : C.valid_branch_chart) (h : C.chart_parametrization_condition β e σ r) {b : Option ℂ}
    (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) : ∑ i with β i = b, e i = C.max_fiber_cardinality := by
  have hr := h.1
  have hn : ‖((r / 2 : ℝ) : ℂ)‖ < r := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have h₀ : ((r / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have h0 : ‖(0 : ℂ)‖ < r := by simpa using hr
  generalize ((r / 2 : ℝ) : ℂ) = t at hn h₀
  have hΔ : MvPolynomial.eval (fun _ => branch_map b 1 t) C.Δ ≠ 0 := fun hz => by
    rcases b with _ | b
    · exact root_separation h hz h₀ hn h0 (by simp [branch_map])
    · have := root_uniqueness h (hb b rfl) hz hn h0 (by simp [branch_map])
      exact h₀ (by simpa [branch_map] using this)
  have key := finsum_roots_decomposition h hb (t := t) ⟨h₀, by rwa [pow_one]⟩ fun _ => (1 : ℕ)
  rw [finsum_one, (sh 1 X C hC).2.1 _ hΔ] at key
  rw [key]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.card_eq_sum_ones, nth_roots_finset_card_punctured_disk_root_topology (h.2.2.1 i).1 h₀]

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.punctured_disk_root_topology
