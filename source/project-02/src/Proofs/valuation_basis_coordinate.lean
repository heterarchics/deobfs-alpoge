import Proofs.submodule_rank_pair_property
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair.pair_valuation_basis_coordinate

open Module IntermediateField
open scoped NNReal

section represents

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {r : ℕ}

def matrix_max_abs_entry (b : Valuation Ω ℝ≥0) (x : Fin r → Ω) : ℝ≥0 := Finset.univ.sup fun i => b (x i)

theorem sum_basis_fun_eq_self (a : Fin r → Ω) : ∑ i, a i • Pi.basisFun Ω (Fin r) i = a := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem valuation_on_basis_fun (b : Valuation Ω ℝ≥0) : orthogonal_basis b (matrix_max_abs_entry (r := r) b) (Pi.basisFun Ω (Fin r)) := by
  intro a
  rw [sum_basis_fun_eq_self]
  rfl

theorem flat_data_existence {e : Fin r → V} (he : LinearIndependent Ω e) :
    ∃ C : V →ₗ[Ω] (Fin r → Ω), ∀ a : Fin r → Ω, C (∑ i, a i • e i) = a := by
  obtain ⟨C, hC⟩ := LinearMap.exists_extend (Basis.span he).equivFun.toLinearMap
  refine ⟨C, fun a => ?_⟩
  have h1 : ∑ i, a i • e i = ((∑ i, a i • Basis.span he i : Submodule.span Ω (Set.range e)) : V) := by
    simp [Basis.span_apply]
  have h2 : (Basis.span he).equivFun (∑ i, a i • Basis.span he i) = a := by
    rw [← Basis.equivFun_symm_apply]
    exact LinearEquiv.apply_symm_apply _ _
  calc C (∑ i, a i • e i)
      = (C ∘ₗ (Submodule.span Ω (Set.range e)).subtype) (∑ i, a i • Basis.span he i) := by rw [h1]; rfl
    _ = a := by rw [hC]; exact h2

theorem smul_prod_distributes {V' : Type} [AddCommGroup V'] [Module Ω V'] (c : Fin r → Ω) (x : Fin r → V)
    (y : Fin r → V') : ∑ i, c i • (x i, y i) = (∑ i, c i • x i, ∑ i, c i • y i) := by
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

variable {L : Type} [Field L] [Algebra L Ω] {t : Ω}

theorem valuation_map_eq_top : admissible_norm (fun (b : ring_hom_data L t) (x : Fin r → Ω) => matrix_max_abs_entry b.1 x) ⊤ := by
  refine ⟨fun b => ⟨r, Pi.basisFun Ω (Fin r), (Pi.basisFun Ω (Fin r)).span_eq, valuation_on_basis_fun b.1⟩,
    finite_intermediate_fields.app_bot, r, Pi.basisFun Ω (Fin r), (Pi.basisFun Ω (Fin r)).span_eq, ?_, 1, one_ne_zero,
    fun b _ => valuation_on_basis_fun b.1⟩
  intro γ b b' hm a
  simp only [sum_basis_fun_eq_self]
  unfold matrix_max_abs_entry
  simp only [hm _]

theorem valuation_kernel_is_zero (hA : combined_axioms_bundle) (hB : transcendental_extension_setup L t) :
    volume_of_submodule (fun (b : ring_hom_data L t) (x : Fin r → Ω) => matrix_max_abs_entry b.1 x) ⊤ = 0 := by
  have hD := (hA.degree L Ω t hB (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)).basis (fun b x => matrix_max_abs_entry b.1 x) r
    (Pi.basisFun Ω (Fin r)) (by rw [(Pi.basisFun Ω (Fin r)).span_eq]; exact valuation_map_eq_top)
    (Pi.basisFun Ω (Fin r)).linearIndependent
  rw [(Pi.basisFun Ω (Fin r)).span_eq] at hD
  rw [hD.2.1]
  have frame_derivative_formula : ∀ b : ring_hom_data L t, atom_2 Ω (matrix_max_abs_entry b.1) (Pi.basisFun Ω (Fin r)) = 1 := by
    intro b
    have h := (hA.norm Ω (Fin r → Ω) (Fin r → Ω) b.1).det_divided_formula (matrix_max_abs_entry b.1) r (Pi.basisFun Ω (Fin r)) 1
      (valuation_on_basis_fun b.1)
    have he : (fun i => ∑ j, (1 : Matrix (Fin r) (Fin r) Ω) i j • Pi.basisFun Ω (Fin r) j) =
        Pi.basisFun Ω (Fin r) := by
      funext i
      simp [Matrix.one_apply]
    rw [he, Matrix.det_one, map_one] at h
    exact h
  simp only [frame_derivative_formula, valuation_one_eq_zero_reduced_basis_valuation]
  exact (hA.mean L Ω t hB).integral_axioms_2.zero_2

end represents

section admissible_pair_structure

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : finite_intermediate_fields L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ} {j : V ≃+ V'}
  {ν : ring_hom_data L t → V → ℝ≥0} {ν' : ring_hom_data L t → V' → ℝ≥0} {e : Fin r → V}

theorem valuation_bound_transfer_pair_valuation_basis_coordinate (hM : integral_valuation_structure L t) (hT : admissible_pair_structure N σ j ν ν' e)
    (hH : ∀ b (a : Fin r → Ω) i, b.1 (a i) ≤ ν b (∑ l, a l • e l)) (b : ring_hom_data L t) (a : Fin r → Ω)
    (i : Fin r) : b.1 (a i) ≤ ν' b (∑ l, a l • j (e l)) := by
  obtain ⟨b', hb'⟩ := hM.move σ b
  have hs : ∑ l, a l • j (e l) = j (∑ l, σ.symm (a l) • e l) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hT.aeval_intertwining, AlgEquiv.apply_symm_apply]
  rw [hs, hT.conj b b' hb']
  calc b.1 (a i) = b'.1 (σ.symm (a i)) := by rw [hb' (σ.symm (a i)), AlgEquiv.apply_symm_apply]
    _ ≤ _ := hH b' (fun l => σ.symm (a l)) i

theorem constant_function_in_set (N : finite_intermediate_fields L t) (c : L) : algebraMap L Ω c ∈ N.1 :=
  N.1.algebraMap_mem ⟨algebraMap L Ω c, L⟮t⟯.algebraMap_mem c⟩

theorem sigma_fixes_algebra_map (σ : Ω ≃ₐ[L⟮t⟯] Ω) (c : L) : σ (algebraMap L Ω c) = algebraMap L Ω c :=
  σ.commutes ⟨algebraMap L Ω c, L⟮t⟯.algebraMap_mem c⟩

theorem valuation_exp_bound (hM : integral_valuation_structure L t) (b : ring_hom_data L t) {d : Ω} (hd : d ∈ N.1) (h1 : b.1 d < 1) :
    (b.1 d : ℝ) ≤ Real.exp (-b.stdBasis_x N) := by
  by_cases h0 : d = 0
  · simp only [h0, Valuation.map_zero, NNReal.coe_zero]
    exact (Real.exp_pos _).le
  obtain ⟨-, -, hn⟩ := hM.pair_AD_satisfies N b
  obtain ⟨n, hn⟩ := hn d hd
  have h_exponent_pos : (0 : ℝ) < b.1 d :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr h0))
  have hlt : (b.1 d : ℝ) < 1 := by exact_mod_cast h1
  have hlg : 0 < neg_log (b.1 d) := by
    unfold neg_log
    have := Real.log_neg h_exponent_pos hlt
    linarith
  have hpos := (hM.pair_AD_satisfies N b).1
  rw [hn] at hlg
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by
    by_contra hc
    have := not_lt.mp hc
    nlinarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 < n := Int.cast_pos.mp quadratic_form_real_part_nonnegativity
    exact_mod_cast this
  have independent_on_Z : b.stdBasis_x N ≤ neg_log (b.1 d) := by
    rw [hn]
    nlinarith
  unfold neg_log at independent_on_Z
  calc (b.1 d : ℝ) = Real.exp (Real.log (b.1 d)) := (Real.exp_log h_exponent_pos).symm
    _ ≤ Real.exp (-b.stdBasis_x N) := Real.exp_le_exp.mpr (by linarith)

theorem valuation_difference_exp_bound (hM : integral_valuation_structure L t) (b : ring_hom_data L t) (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) {g : Ω}
    (hg : g ∈ N.1) (h1 : b.1 g ≤ 1) : (b.1 (g - σ g) : ℝ) ≤ Real.exp (-b.stdBasis_x N) := by
  obtain ⟨c, hc⟩ := hM.residue b g h1
  have hd : g - algebraMap L Ω c ∈ N.1 := N.1.sub_mem hg (constant_function_in_set N c)
  have theorem_aux : σ (g - algebraMap L Ω c) = σ g - algebraMap L Ω c := by rw [map_sub, sigma_fixes_algebra_map]
  have he : g - σ g = (g - algebraMap L Ω c) - σ (g - algebraMap L Ω c) := by rw [theorem_aux]; ring
  have h3 := valuation_exp_bound hM b hd hc
  have h2 : (b.1 (σ (g - algebraMap L Ω c)) : ℝ) ≤ Real.exp (-b.stdBasis_x N) := by rw [hcol _ hd]; exact h3
  rw [he]
  have := Valuation.map_sub b.1 (g - algebraMap L Ω c) (σ (g - algebraMap L Ω c))
  calc (b.1 ((g - algebraMap L Ω c) - σ (g - algebraMap L Ω c)) : ℝ)
      ≤ ((max (b.1 (g - algebraMap L Ω c)) (b.1 (σ (g - algebraMap L Ω c))) : ℝ≥0) : ℝ) := by
        exact_mod_cast this
    _ ≤ _ := by rw [NNReal.coe_max]; exact max_le h3 h2

variable (N σ) in
def epsilon_nnreal (b : ring_hom_data L t) : ℝ≥0 := ⟨Real.exp (-galois_invariant_weight N σ b), (Real.exp_pos _).le⟩

theorem epsilon_coe_real (b : ring_hom_data L t) : (epsilon_nnreal N σ b : ℝ) = Real.exp (-galois_invariant_weight N σ b) := rfl

theorem epsilon_log_equals_exponent (b : ring_hom_data L t) : neg_log (epsilon_nnreal N σ b) = galois_invariant_weight N σ b := by
  simp [neg_log, epsilon_coe_real]

theorem epsilon_pos_pair_valuation_basis_coordinate (b : ring_hom_data L t) : 0 < epsilon_nnreal N σ b :=
  NNReal.coe_pos.mp (Real.exp_pos _)

theorem coordinate_difference_valuation_bound (hM : integral_valuation_structure L t) (hT : admissible_pair_structure N σ j ν ν' e)
    (hH : ∀ b (a : Fin r → Ω) i, b.1 (a i) ≤ ν b (∑ l, a l • e l)) {C : V →ₗ[Ω] (Fin r → Ω)}
    {C' : V' →ₗ[Ω] (Fin r → Ω)} (hC : ∀ a, C (∑ i, a i • e i) = a) (hC' : ∀ a, C' (∑ i, a i • j (e i)) = a)
    (b : ring_hom_data L t) (p : V × V') (hp : p ∈ pair_test_set N σ j ν ν' e b) (i : Fin r) :
    b.1 ((C p.1 - C' p.2) i) ≤ epsilon_nnreal N σ b := by
  rw [← NNReal.coe_le_coe, epsilon_coe_real]
  rcases hp with ⟨⟨g, h_g_le_n, hg⟩, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · have hp2 : p.2 = ∑ l, σ (g l) • j (e l) := by
      rw [h2, hg, map_sum]
      exact Finset.sum_congr rfl fun l _ => hT.aeval_intertwining _ _
    have hb1 : b.1 (g i) ≤ 1 := (hH b g i).trans (hg ▸ h3)
    have hb2 : b.1 (σ (g i)) ≤ 1 := (valuation_bound_transfer_pair_valuation_basis_coordinate hM hT hH b (fun l => σ (g l)) i).trans (hp2 ▸ h4)
    rw [hp2, hg, hC, hC' (fun l => σ (g l)), Pi.sub_apply]
    unfold galois_invariant_weight
    split_ifs with hcol
    · exact valuation_difference_exp_bound hM b hcol (h_g_le_n i) hb1
    · rw [neg_zero, Real.exp_zero]
      have := Valuation.map_sub b.1 (g i) (σ (g i))
      exact_mod_cast this.trans (max_le hb1 hb2)
  · obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h1
    obtain ⟨a', ha'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h2
    simp only [Function.comp_apply] at ha'
    have hb1 : b.1 (a i) ≤ ν b p.1 := ha ▸ hH b a i
    have hb2 : b.1 (a' i) ≤ ν' b p.2 := ha' ▸ valuation_bound_transfer_pair_valuation_basis_coordinate hM hT hH b a' i
    rw [← ha, ← ha', hC, hC', Pi.sub_apply]
    have := (Valuation.map_sub b.1 (a i) (a' i)).trans (max_le_max hb1 hb2)
    exact le_trans (by exact_mod_cast this) h3

theorem pair_projection_bound (hM : integral_valuation_structure L t) (hG : subadditive_monotone_functional) (hT : admissible_pair_structure N σ j ν ν' e)
    (hH : ∀ b (a : Fin r → Ω) i, b.1 (a i) ≤ ν b (∑ l, a l • e l)) {C : V →ₗ[Ω] (Fin r → Ω)}
    {C' : V' →ₗ[Ω] (Fin r → Ω)} (hC : ∀ a, C (∑ i, a i • e i) = a) (hC' : ∀ a, C' (∑ i, a i • j (e i)) = a)
    (b : ring_hom_data L t) (h_deformation : Submodule.span Ω (pair_test_set N σ j ν ν' e b) = both Ω j e) (v : V × V')
    (frame_derivative_formula : v ∈ both Ω j e) :
    matrix_max_abs_entry b.1 ((C ∘ₗ LinearMap.fst Ω V V' - C' ∘ₗ LinearMap.snd Ω V V') v) ≤
      epsilon_nnreal N σ b * pair_norm_function N σ j ν ν' e b v := by
  refine (hG Ω (V × V') (Fin r → Ω) (Fin r → Ω) b.1 (pair_test_set N σ j ν ν' e b)).1 (matrix_max_abs_entry b.1) ⊤ _
    (epsilon_nnreal N σ b) ⟨r, Pi.basisFun Ω (Fin r), (Pi.basisFun Ω (Fin r)).span_eq, valuation_on_basis_fun b.1⟩
    (fun p hp => ⟨Submodule.mem_top, Finset.sup_le fun i _ => ?_⟩) v (h_deformation ▸ frame_derivative_formula)
  exact coordinate_difference_valuation_bound hM hT hH hC hC' b p hp i

end admissible_pair_structure

end bounded_height_framework.reduced_basis_valuation.Pair.pair_valuation_basis_coordinate
