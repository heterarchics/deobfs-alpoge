import Proofs.norm_bound_approximation
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation
open scoped NNReal Classical Matrix

namespace graded_family_basis_construction

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {r : ℕ}

theorem scale_zero_id : up K (0 : Fin r → Ω) = 0 := by
  ext <;> simp [up]

theorem up_add_graded_family_basis_construction (a c : Fin r → Ω) : up K (a + c) = up K a + up K c := by
  ext <;> simp [up]

theorem up_commutes_with_smul (c : Ω) (a : Fin r → Ω) : up K (c • a) = algebraMap Ω K c • up K a := by
  ext <;> simp [up, Algebra.smul_def]

def basis_candidate (ε : Matrix (Fin r) (Fin r) Ω) : Fin (r + 1) → multiplicative_submultiplicative K r :=
  Fin.lastCases (0, 1) fun i => up K (ε i)

theorem basis_candidate_linear_independent (ε : Matrix (Fin r) (Fin r) Ω) (hε : ε.det ≠ 0) :
    LinearIndependent K (basis_candidate (K := K) ε) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_castSucc] at hg
  simp only [basis_candidate, Fin.lastCases_castSucc, Fin.lastCases_last] at hg
  have h2 := congrArg Prod.snd hg
  simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, up, mul_zero, Finset.sum_const_zero, zero_add,
    Prod.snd_zero, smul_eq_mul, mul_one] at h2
  have h1 := congrArg Prod.fst hg
  simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, h2, zero_smul, add_zero] at h1
  have frame_derivative_formula : (fun i : Fin r => g i.castSucc) ᵥ* ε.map (algebraMap Ω K) = 0 := by
    ext j
    have := congrFun h1 j
    simpa [up, Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm] using this
  have det_bound_divisibility : (ε.map (algebraMap Ω K)).det ≠ 0 := by
    rw [show (ε.map (algebraMap Ω K)).det = algebraMap Ω K ε.det from (RingHom.map_det _ _).symm]
    exact (map_ne_zero _).2 hε
  have hz : (fun i : Fin r => g i.castSucc) = 0 := by
    by_contra kernel_nonzero
    exact det_bound_divisibility (Matrix.exists_vecMul_eq_zero_iff.1 ⟨_, kernel_nonzero, frame_derivative_formula⟩)
  intro i
  induction i using Fin.lastCases with
  | last => exact h2
  | cast i => exact congrFun hz i

theorem index_card_equality : Fintype.card (Fin (r + 1)) = finrank K (multiplicative_submultiplicative K r) := by
  simp [Module.finrank_prod]

theorem exists_basis_from_det (ε : Matrix (Fin r) (Fin r) Ω) (hε : ε.det ≠ 0) :
    ∃ e : Basis (Fin (r + 1)) K (multiplicative_submultiplicative K r), basis_from_matrix_condition ε e := by
  refine ⟨basisOfLinearIndependentOfCardEqFinrank (basis_candidate_linear_independent ε hε) index_card_equality, ?_, ?_⟩
  · intro i
    simp [basis_candidate]
  · simp [basis_candidate]

theorem up_span_mem_submodule {M : Submodule K (multiplicative_submultiplicative K r)} (E : Set (Fin r → Ω)) (hE : ∀ e ∈ E, up K e ∈ M) {v : Fin r → Ω}
    (frame_derivative_formula : v ∈ Submodule.span Ω E) : up K v ∈ M := by
  induction frame_derivative_formula using Submodule.span_induction with
  | mem e he => exact hE e he
  | zero => rw [scale_zero_id]; exact M.zero_mem
  | add a c _ _ ha hc => rw [up_add_graded_family_basis_construction]; exact M.add_mem ha hc
  | smul c a _ ha => rw [up_commutes_with_smul]; exact M.smul_mem _ ha

theorem submodule_is_top_graded_family_basis_construction {M : Submodule K (multiplicative_submultiplicative K r)} (E : Set (Fin r → Ω)) (hE : ∀ e ∈ E, up K e ∈ M)
    (h_deformation : Submodule.span Ω E = ⊤) (w : Fin r → K) {σ : K} (hσ : σ ≠ 0) (hw : ((w, σ) : multiplicative_submultiplicative K r) ∈ M) :
    M = ⊤ := by
  have hbase : ∀ v : Fin r → K, ((v, 0) : multiplicative_submultiplicative K r) ∈ M := by
    intro v
    have frame_derivative_formula : ((v, 0) : multiplicative_submultiplicative K r) = ∑ j, v j • up K (Pi.single j (1 : Ω)) := by
      ext i
      · simp [up, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [up, Prod.snd_sum]
    rw [frame_derivative_formula]
    exact M.sum_mem fun j _ => M.smul_mem _ (up_span_mem_submodule E hE (h_deformation ▸ Submodule.mem_top))
  rw [eq_top_iff]
  rintro ⟨v, c⟩ -
  have hvc : ((v, c) : multiplicative_submultiplicative K r) = (c / σ) • ((w, σ) : multiplicative_submultiplicative K r) + ((v - (c / σ) • w, 0) : multiplicative_submultiplicative K r) := by
    ext i
    · simp
    · simp [div_mul_cancel₀ _ hσ]
  rw [hvc]
  exact M.add_mem (M.smul_mem _ hw) (hbase _)

theorem span_G_is_top {L : Type} [Field L] [Algebra L Ω] {t : Ω} {x : K} (k : main_prop_structure) (product_gaussian_measure : valuation_divisibility_axioms) (hL : transcendental_extension_setup L t)
    (hx : transcendental_extension_setup Ω x) {A A' : Derivation ℤ K K} {κ : Fin r → Ω} {ν : ring_hom_data L t → (Fin r → Ω) → ℝ≥0}
    {P : Finset (Fin r → Ω)} {G : Finset (multiplicative_submultiplicative K r)} {D full_reduction_construction admissible_degree_instances : lattice_integral_closure K} (hS : approx_condition_A A A' κ ν P G D full_reduction_construction admissible_degree_instances) :
    Submodule.span K (G : Set (multiplicative_submultiplicative K r)) = ⊤ := by
  have := hx.closed
  obtain ⟨b⟩ := k.nonempty_scheme_height_bounds hL
  obtain ⟨u, θ, y, hu, hθ, hy, -, p, -, -, w, hG⟩ := hS.shape b ⊤ fun _ _ => ValuationSubring.mem_top _
  have hu0 := ((product_gaussian_measure K ⊤).2.1 D u hu).1
  have h_siegel_exists := ((product_gaussian_measure K ⊤).2.1 full_reduction_construction θ hθ).1
  have hy0 := ((product_gaussian_measure K ⊤).2.1 (-admissible_degree_instances) y hy).1
  set M := Submodule.span K (G : Set (multiplicative_submultiplicative K r))
  have key : ∀ s, s ∈ Submodule.span (⊤ : ValuationSubring K) (G : Set (multiplicative_submultiplicative K r)) → s ∈ M := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span hg
    | zero => exact M.zero_mem
    | add a c _ _ ha hc => exact M.add_mem ha hc
    | smul c a _ ha => exact M.smul_mem (c : K) ha
  have gen : ∀ s, s ∈ (fun e => u • up K e) '' {v | ν b v ≤ 1} ∪ {(u / y) • up K p, (w, u * θ * y)} → s ∈ M :=
    fun s hs => key s (hG ▸ Submodule.subset_span hs)
  have hE : ∀ e ∈ {v | ν b v ≤ 1}, up K e ∈ M := by
    intro e he
    have h1 := gen _ (Set.mem_union_left _ (Set.mem_image_of_mem _ he))
    have h2 := M.smul_mem u⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hu0, one_smul] at h2
  obtain ⟨n, e, he, h_witness_3⟩ := hS.combined_axioms.1 b
  have h_deformation : Submodule.span Ω {v | ν b v ≤ 1} = ⊤ := by
    rw [eq_top_iff, ← he]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    have hi := h_witness_3 (Pi.single i 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hi
    show ν b (e i) ≤ 1
    rw [hi]
    refine Finset.sup_le fun j _ => ?_
    by_cases hj : j = i <;> simp [hj]
  exact submodule_is_top_graded_family_basis_construction _ hE h_deformation w (mul_ne_zero (mul_ne_zero hu0 h_siegel_exists) hy0)
    (gen _ (Set.mem_union_right _ (Set.mem_insert_of_mem _ rfl)))

end graded_family_basis_construction

theorem implication_chain_b_instance : implication_chain_three_hypotheses_to_conclusion_b := by
  intro k h_index product_gaussian_measure L Ω K _ _ _ _ _ t x hL hx A A' _hA r κ ν P G D full_reduction_construction admissible_degree_instances hS
  exact ⟨graded_family_basis_construction.span_G_is_top k product_gaussian_measure hL hx hS, fun ε hε => graded_family_basis_construction.exists_basis_from_det ε hε⟩
