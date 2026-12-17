module

public import Proofs.integral_covering_existence
public import Proofs.going_down_regular_rings
public import Proofs.idempotent_splitting_domain

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.extended_scheme_height_properties

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable {K : Type} [Field K]

namespace tale_chart_data

private theorem derivation_chain_rule_mvpolynomial_derivation_jacobian_etale {R M σ : Type} [CommRing R] [Algebra R K] [AddCommGroup M]
    [Module K M] [Module R M] [Fintype σ] (D : Derivation R K M) (z : σ → K)
    (q : MvPolynomial σ ℤ) :
    D (aeval z q) = ∑ l, aeval z (pderiv l q) • D (z l) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C c =>
    simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_smul]
  | mul_X p i hp =>
    have e : ∀ l, aeval z (pderiv l (p * X i)) • D (z l) =
        z i • (aeval z (pderiv l p) • D (z l)) +
          (if l = i then aeval z p • D (z i) else 0) := by
      intro l
      rw [Derivation.leibniz, pderiv_X]
      by_cases h : l = i
      · subst h; simp [add_smul, mul_smul, add_comm]
      · simp [h, mul_smul]
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, ← Finset.smul_sum, ← hp,
      Finset.sum_ite_eq']
    simp [Derivation.leibniz, add_comm]

theorem aeval_in_subring_derivation_jacobian_etale {σ : Type} {B : Subring K} (z : σ → K) (hz : ∀ m, z m ∈ B)
    (p : MvPolynomial σ ℤ) : aeval z p ∈ B := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa using B.add_mem hp hq
  | mul_X p m hp => simpa using B.mul_mem hp (hz m)


variable [CharZero K] {n : ℕ} {y : Fin 0 → K}

def jacobian_matrix_of_system (A : tale_chart_data y n) :
    Matrix (Fin A.s) (Fin A.s) (MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin A.s) ℤ) :=
  Matrix.of fun i j => pderiv (.inr (.inr j)) (A.ρ i)

def inverse_jacobian_coefficient (A : tale_chart_data y n) (j : Fin A.s) (l : Fin n) :
    MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin A.s) ℤ :=
  -(A.inv * ∑ i, (jacobian_matrix_of_system A).adjugate j i * pderiv (.inr (.inl l)) (A.ρ i))

theorem derivation_via_inverse_jacobian {R M : Type} [CommRing R] [Algebra R K] [AddCommGroup M]
    [Module K M] [Module R M] (D : Derivation R K M) (A : tale_chart_data y n) (j : Fin A.s) :
    D (A.x (.inr j)) =
      ∑ l, aeval (Sum.elim y A.x) (inverse_jacobian_coefficient A j l) • D (A.x (.inl l)) := by
  set z := Sum.elim y A.x
  set J : Matrix (Fin A.s) (Fin A.s) K := (aeval z).toRingHom.mapMatrix (jacobian_matrix_of_system A)
  have height_bound_bilinear : ∀ i, ∑ j', J i j' • D (A.x (.inr j')) =
      -∑ l, aeval z (pderiv (.inr (.inl l)) (A.ρ i)) • D (A.x (.inl l)) := by
    intro i
    have h := derivation_chain_rule_mvpolynomial_derivation_jacobian_etale D z (A.ρ i)
    rw [A.root i, map_zero, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h
    rw [eq_neg_iff_add_eq_zero, add_comm]
    simpa [J, z, jacobian_matrix_of_system] using h.symm
  have det_bound_divisibility : aeval z A.inv * J.det = 1 := by
    have h := A.unit
    rw [map_mul] at h
    rw [← h, show J.det = aeval z (jacobian_matrix_of_system A).det from
      (RingHom.map_det (aeval z).toRingHom (jacobian_matrix_of_system A)).symm]
    rfl
  have hadj : ∀ j i, aeval z ((jacobian_matrix_of_system A).adjugate j i) = J.adjugate j i := by
    intro j i
    rw [show J.adjugate = (aeval z).toRingHom.mapMatrix (jacobian_matrix_of_system A).adjugate from
      (RingHom.map_adjugate _ _).symm]
    rfl
  have h_indep_15 : J.det • D (A.x (.inr j)) = ∑ i, J.adjugate j i •
      -∑ l, aeval z (pderiv (.inr (.inl l)) (A.ρ i)) • D (A.x (.inl l)) := by
    simp_rw [← height_bound_bilinear, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
    simp
  calc D (A.x (.inr j)) = aeval z A.inv • (J.det • D (A.x (.inr j))) := by
        rw [smul_smul, det_bound_divisibility, one_smul]
    _ = _ := by
        rw [h_indep_15]
        simp only [inverse_jacobian_coefficient, map_neg, map_mul, map_sum, hadj, Finset.smul_sum, smul_neg,
          Finset.sum_neg_distrib, smul_smul, neg_smul, Finset.mul_sum, Finset.sum_smul]
        rw [Finset.sum_comm]

theorem subfield_generated_by_top {ι : Type} {x : ι → K} (h : gen x = ⊤) (F : Subfield K)
    (hF : ∀ i, x i ∈ F) (w : K) : w ∈ F := by
  let F' : IntermediateField ℚ K :=
    { F with algebraMap_mem' := fun q => by simp }
  have hle : gen x ≤ F' := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hF i)
  exact hle (h ▸ IntermediateField.mem_top)

private def kernel_of_derivation_is_subfield_derivation_jacobian_etale {R M : Type} [CommRing R] [Algebra R K] [AddCommGroup M]
    [Module K M] [Module R M] (D : Derivation R K M) (V : Submodule K M) : Subfield K where
  carrier := {w | D w ∈ V}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Derivation.leibniz] at *
    exact V.add_mem (V.smul_mem _ hb) (V.smul_mem _ ha)
  one_mem' := by simp
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact V.add_mem ha hb
  zero_mem' := by simp
  neg_mem' ha := by
    simp only [Set.mem_ofPred_eq, map_neg] at *
    exact V.neg_mem ha
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq, Derivation.leibniz_inv] at *
    exact V.smul_mem _ ha


section Independent

open scoped IntermediateField.algebraAdjoinAdjoin

variable {k : Type} [Field k] [Algebra k K]

private theorem kaehler_differential_vanishes_on_adjoin (A : tale_chart_data y n) (w : K) :
    KaehlerDifferential.D (IntermediateField.adjoin k (Set.range fun l => A.x (.inl l))) K w =
      0 := by
  set L := IntermediateField.adjoin k (Set.range fun l => A.x (.inl l))
  have hu : ∀ l, KaehlerDifferential.D L K (A.x (.inl l)) = 0 := fun l =>
    (KaehlerDifferential.D L K).map_algebraMap
      (⟨A.x (.inl l), IntermediateField.subset_adjoin k _ ⟨l, rfl⟩⟩ : L)
  have hmem := subfield_generated_by_top A.top (kernel_of_derivation_is_subfield_derivation_jacobian_etale (KaehlerDifferential.D L K) ⊥) ?_ w
  · exact (Submodule.mem_bot K).mp hmem
  rintro (i | m)
  · exact i.elim0
  · change KaehlerDifferential.D L K (A.x m) ∈ (⊥ : Submodule K _)
    rw [Submodule.mem_bot]
    rcases m with l | j
    · exact hu l
    · rw [derivation_via_inverse_jacobian _ A j]
      exact Finset.sum_eq_zero fun l _ => by rw [hu l, smul_zero]

private theorem transcendence_basis_from_algebra (A : tale_chart_data y n) (pred_trace : has_transcendence_basis k K n) :
    IsTranscendenceBasis k fun l => A.x (.inl l) := by
  classical
  set u : Fin n → K := fun l => A.x (.inl l)
  set L := IntermediateField.adjoin k (Set.range u)
  have hsub : Subsingleton Ω[K⁄L] := by
    have key : ∀ ω : Ω[K⁄L], ω = 0 := by
      intro ω
      have hω : ω ∈ Submodule.span K (Set.range (KaehlerDifferential.D L K)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      induction hω using Submodule.span_induction with
      | mem x hx => obtain ⟨w, rfl⟩ := hx; exact kaehler_differential_vanishes_on_adjoin A w
      | zero => rfl
      | add _ _ _ _ h1 h2 => rw [h1, h2, add_zero]
      | smul c _ _ h => rw [h, smul_zero]
    exact ⟨fun a b => by rw [key a, key b]⟩
  have : Algebra.FormallyUnramified L K := ⟨hsub⟩
  have hfg : (⊤ : IntermediateField L K).FG := by
    refine ⟨Finset.univ.image A.x, ?_⟩
    rw [eq_top_iff]
    intro w _
    refine subfield_generated_by_top A.top
      (IntermediateField.adjoin L (↑(Finset.univ.image A.x) : Set K)).toSubfield ?_ w
    rintro (i | m)
    · exact i.elim0
    · exact IntermediateField.subset_adjoin L _ (by simp)
  have : Algebra.EssFiniteType L K := IntermediateField.fg_top_iff.mp hfg
  have : Algebra.IsSeparable L K := Algebra.FormallyUnramified.isSeparable L K
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range u)) K :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin k (Set.range u)) L K
  obtain ⟨s, hs⟩ := pred_trace
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k u
    hs.cardinalMk_eq_trdeg.le

end Independent

section Presentation

variable (k : Type) [Field k]

private abbrev nested_mv_polynomial_ring (n s : ℕ) : Type := MvPolynomial (Fin s ⊕ Unit) (MvPolynomial (Fin n) k)

private def variable_mapping_into_nested_ring (n s : ℕ) : Fin 0 ⊕ Fin n ⊕ Fin s → nested_mv_polynomial_ring k n s :=
  Sum.elim (fun i => i.elim0) (Sum.elim (fun l => C (X l)) (fun j => X (.inl j)))

private def aeval_to_nested_ring (n s : ℕ) : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin s) ℤ →ₐ[ℤ] nested_mv_polynomial_ring k n s :=
  aeval (variable_mapping_into_nested_ring k n s)

private def presentation_generators_derivation_jacobian_etale (A : tale_chart_data y n) : Fin A.s ⊕ Unit → nested_mv_polynomial_ring k n A.s :=
  Sum.elim (fun i => aeval_to_nested_ring k n A.s (A.ρ i))
    (fun _ => X (.inr ()) * aeval_to_nested_ring k n A.s (jacobian_matrix_of_system A).det - 1)

private abbrev quotient_presentation_ring (A : tale_chart_data y n) : Type :=
  nested_mv_polynomial_ring k n A.s ⧸ Ideal.span (Set.range (presentation_generators_derivation_jacobian_etale k A))

private theorem pderiv_commutes_with_aeval_derivation_jacobian_etale {s : ℕ} (a : Fin s) (g : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin s) ℤ) :
    pderiv (.inl a) (aeval_to_nested_ring k n s g) = aeval_to_nested_ring k n s (pderiv (.inr (.inr a)) g) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C c => simp [aeval_to_nested_ring]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, map_add]
    rw [show aeval_to_nested_ring k n s (X m) = variable_mapping_into_nested_ring k n s m from aeval_X _ _]
    rcases m with i | l | j
    · exact i.elim0
    · simp [variable_mapping_into_nested_ring, pderiv_X]
    · simp [variable_mapping_into_nested_ring, pderiv_X, Pi.single_apply]

private theorem pderiv_unit_variable_vanishes {s : ℕ} (g : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin s) ℤ) :
    pderiv (.inr ()) (aeval_to_nested_ring k n s g) = 0 := by
  classical
  induction g using MvPolynomial.induction_on with
  | C c => simp [aeval_to_nested_ring]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p m hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, mul_zero, add_zero]
    rw [show aeval_to_nested_ring k n s (X m) = variable_mapping_into_nested_ring k n s m from aeval_X _ _]
    rcases m with i | l | j
    · exact i.elim0
    · simp [variable_mapping_into_nested_ring]
    · simp [variable_mapping_into_nested_ring, pderiv_X]

variable (A : tale_chart_data y n)

private def presubmersive_presentation : Algebra.PreSubmersivePresentation (MvPolynomial (Fin n) k) (quotient_presentation_ring k A)
    (Fin A.s ⊕ Unit) (Fin A.s ⊕ Unit) :=
  Algebra.PreSubmersivePresentation.naive (v := presentation_generators_derivation_jacobian_etale k A) id Function.injective_id

private theorem jacobi_matrix_entries (i j : Fin A.s ⊕ Unit) :
    (presubmersive_presentation k A).jacobiMatrix i j = pderiv i (presentation_generators_derivation_jacobian_etale k A j) :=
  Algebra.PreSubmersivePresentation.jacobiMatrix_naive _ _ _ _ i j

private theorem jacobi_determinant_formula : (presubmersive_presentation k A).jacobiMatrix.det =
    aeval_to_nested_ring k n A.s (jacobian_matrix_of_system A).det * aeval_to_nested_ring k n A.s (jacobian_matrix_of_system A).det := by
  set M := (presubmersive_presentation k A).jacobiMatrix
  have h21 : M.toBlocks₂₁ = 0 := by
    refine Matrix.ext fun u b => ?_
    cases u
    simp [M, Matrix.toBlocks₂₁, jacobi_matrix_entries, presentation_generators_derivation_jacobian_etale, pderiv_unit_variable_vanishes]
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁]
  congr 1
  · have : M.toBlocks₁₁ = (aeval_to_nested_ring k n A.s).toRingHom.mapMatrix (jacobian_matrix_of_system A).transpose := by
      refine Matrix.ext fun a b => ?_
      simp [M, Matrix.toBlocks₁₁, jacobi_matrix_entries, presentation_generators_derivation_jacobian_etale, pderiv_commutes_with_aeval_derivation_jacobian_etale, jacobian_matrix_of_system]
    rw [this, ← RingHom.map_det, Matrix.det_transpose]
    rfl
  · rw [Matrix.det_unique]
    simp [M, Matrix.toBlocks₂₂, jacobi_matrix_entries, presentation_generators_derivation_jacobian_etale, pderiv_unit_variable_vanishes, pderiv_X]

private theorem det_is_unit_in_quotient : IsUnit (algebraMap (nested_mv_polynomial_ring k n A.s) (quotient_presentation_ring k A)
    (aeval_to_nested_ring k n A.s (jacobian_matrix_of_system A).det)) := by
  refine isUnit_iff_exists_inv.mpr
    ⟨algebraMap _ (quotient_presentation_ring k A) (X (Sum.inr ()) : nested_mv_polynomial_ring k n A.s), ?_⟩
  rw [← map_mul, mul_comm, ← map_one (algebraMap (nested_mv_polynomial_ring k n A.s) (quotient_presentation_ring k A)),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨.inr (), rfl⟩

private def submersive_presentation_derivation_jacobian_etale : Algebra.SubmersivePresentation (MvPolynomial (Fin n) k) (quotient_presentation_ring k A)
    (Fin A.s ⊕ Unit) (Fin A.s ⊕ Unit) where
  __ := presubmersive_presentation k A
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, jacobi_determinant_formula, map_mul]
    exact (det_is_unit_in_quotient k A).mul (det_is_unit_in_quotient k A)

private theorem etale_presentation : Algebra.Etale (MvPolynomial (Fin n) k) (quotient_presentation_ring k A) := by
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial (Fin n) k)
      (quotient_presentation_ring k A) :=
    (submersive_presentation_derivation_jacobian_etale k A).isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  infer_instance

end Presentation

section Quotient

variable (k : Type) [Field k] [Algebra k K] (A : tale_chart_data y n)

private def eval_ring_hom_derivation_jacobian_etale : nested_mv_polynomial_ring k n A.s →+* K :=
  eval₂Hom (aeval fun l => A.x (.inl l) : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom
    (Sum.elim (fun j => A.x (.inr j)) fun _ => aeval (Sum.elim y A.x) A.inv)

private theorem eval_ring_hom_commutes_derivation_jacobian_etale (g : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin A.s) ℤ) :
    eval_ring_hom_derivation_jacobian_etale k A (aeval_to_nested_ring k n A.s g) = aeval (Sum.elim y A.x) g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [aeval_to_nested_ring]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m hp =>
    rw [map_mul, map_mul, hp, map_mul]
    congr 1
    rw [show aeval_to_nested_ring k n A.s (X m) = variable_mapping_into_nested_ring k n A.s m from aeval_X _ _]
    rcases m with i | l | j
    · exact i.elim0
    · simp [variable_mapping_into_nested_ring, eval_ring_hom_derivation_jacobian_etale]
    · simp [variable_mapping_into_nested_ring, eval_ring_hom_derivation_jacobian_etale]

private theorem ideal_in_ker :
    Ideal.span (Set.range (presentation_generators_derivation_jacobian_etale k A)) ≤ RingHom.ker (eval_ring_hom_derivation_jacobian_etale k A) := by
  rw [Ideal.span_le]
  rintro _ ⟨i | _, rfl⟩
  · simp [presentation_generators_derivation_jacobian_etale, eval_ring_hom_commutes_derivation_jacobian_etale, A.root i]
  · have h : aeval (Sum.elim y A.x) A.inv * aeval (Sum.elim y A.x) (jacobian_matrix_of_system A).det = 1 := by
      rw [← map_mul]; exact A.unit
    simp only [SetLike.mem_coe, RingHom.mem_ker, presentation_generators_derivation_jacobian_etale, Sum.elim_inr, map_sub, map_mul, map_one,
      eval_ring_hom_commutes_derivation_jacobian_etale]
    rw [show eval_ring_hom_derivation_jacobian_etale k A (X (Sum.inr ())) = aeval (Sum.elim y A.x) A.inv by simp [eval_ring_hom_derivation_jacobian_etale], h,
      sub_self]

private def quotient_lift_x : quotient_presentation_ring k A →+* K :=
  Ideal.Quotient.lift _ (eval_ring_hom_derivation_jacobian_etale k A) fun _ ha => RingHom.mem_ker.mp (ideal_in_ker k A ha)

private theorem quotient_lift_on_algebra_map (r : MvPolynomial (Fin n) k) :
    quotient_lift_x k A (algebraMap _ (quotient_presentation_ring k A) r) = aeval (fun l => A.x (.inl l)) r := by
  rw [IsScalarTower.algebraMap_apply _ (nested_mv_polynomial_ring k n A.s) (quotient_presentation_ring k A),
    Ideal.Quotient.algebraMap_eq, quotient_lift_x, Ideal.Quotient.lift_mk]
  simp [eval_ring_hom_derivation_jacobian_etale]

private theorem quotient_lift_mem_adjoin (c : quotient_presentation_ring k A) :
    quotient_lift_x k A c ∈ Algebra.adjoin k (Set.range A.x) := by
  set B := Algebra.adjoin k (Set.range A.x)
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [quotient_lift_x, Ideal.Quotient.lift_mk]
  induction g using MvPolynomial.induction_on with
  | C r =>
    have hr : aeval (fun l => A.x (.inl l)) r ∈
        Algebra.adjoin k (Set.range fun l => A.x (.inl l)) := by
      rw [← MvPolynomial.aeval_range]; exact ⟨r, rfl⟩
    have hle : Algebra.adjoin k (Set.range fun l => A.x (.inl l)) ≤ B :=
      Algebra.adjoin_mono (by rintro _ ⟨l, rfl⟩; exact ⟨.inl l, rfl⟩)
    simpa [eval_ring_hom_derivation_jacobian_etale] using hle hr
  | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
  | mul_X p m hp =>
    rw [map_mul]
    refine B.mul_mem hp ?_
    rcases m with j | _
    · have h : A.x (.inr j) ∈ B := Algebra.subset_adjoin ⟨.inr j, rfl⟩
      simpa [eval_ring_hom_derivation_jacobian_etale] using h
    · simp only [eval_ring_hom_derivation_jacobian_etale, coe_eval₂Hom, eval₂_X, Sum.elim_inr]
      refine aeval_in_subring_derivation_jacobian_etale (B := B.toSubring) _ (fun m => ?_) _
      rcases m with i | m
      · exact i.elim0
      · exact Algebra.subset_adjoin ⟨m, rfl⟩

private def cod_restrict_to_adjoin : quotient_presentation_ring k A →+* Algebra.adjoin k (Set.range A.x) :=
  (quotient_lift_x k A).codRestrict _ (quotient_lift_mem_adjoin k A)

private theorem cod_restrict_surjective : Function.Surjective (cod_restrict_to_adjoin k A) := by
  rintro ⟨b, hb⟩
  suffices ∃ c, quotient_lift_x k A c = b by
    obtain ⟨c, hc⟩ := this
    exact ⟨c, Subtype.ext hc⟩
  induction hb using Algebra.adjoin_induction with
  | mem w hw =>
    obtain ⟨m, rfl⟩ := hw
    rcases m with l | j
    · exact ⟨algebraMap (MvPolynomial (Fin n) k) (quotient_presentation_ring k A) (X l), by
        rw [quotient_lift_on_algebra_map, aeval_X]⟩
    · refine ⟨Ideal.Quotient.mk _ (X (.inl j)), ?_⟩
      simp [quotient_lift_x, eval_ring_hom_derivation_jacobian_etale]
  | algebraMap r =>
    exact ⟨algebraMap (MvPolynomial (Fin n) k) (quotient_presentation_ring k A) (C r), by
      rw [quotient_lift_on_algebra_map, aeval_C]⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, by rw [map_add, hc, hd]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c * d, by rw [map_mul, hc, hd]⟩

private theorem kernel_trivial_on_mv_polynomial (pred_trace : has_transcendence_basis k K n) :
    (RingHom.ker (cod_restrict_to_adjoin k A)).under (MvPolynomial (Fin n) k) = ⊥ := by
  rw [eq_bot_iff]
  intro r hr
  rw [Ideal.mem_bot]
  have h1 : cod_restrict_to_adjoin k A (algebraMap _ _ r) = 0 := hr
  have h2 : aeval (fun l => A.x (.inl l)) r = 0 := by
    rw [← quotient_lift_on_algebra_map]
    exact congrArg Subtype.val h1
  exact (transcendence_basis_from_algebra A pred_trace).1 (h2.trans (map_zero _).symm)

theorem localization_at_prime_is_regular_derivation_jacobian_etale (pred_trace : has_transcendence_basis k K n)
    (q : PrimeSpectrum (Algebra.adjoin k (Set.range A.x))) :
    IsRegularLocalRing (Localization.AtPrime q.asIdeal) := by
  set R := MvPolynomial (Fin n) k
  set φ := cod_restrict_to_adjoin k A
  have := etale_presentation k A
  set q' := q.asIdeal.comap φ
  have : q'.IsPrime := Ideal.comap_isPrime _ _
  set D := Localization.AtPrime q'
  have : IsRegularLocalRing D := etale_localization_regular R _ q'
  have : IsDomain D := bounded_height_framework.ring_localization_derivation.etale_localization_is_domain (P := R) q'
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have : (RingHom.ker (algebraMap (quotient_presentation_ring k A) D)).IsPrime := RingHom.ker_isPrime _
  have hle : RingHom.ker (algebraMap (quotient_presentation_ring k A) D) ≤ RingHom.ker φ := by
    intro c hc
    obtain ⟨⟨t, ht⟩, htc⟩ := (IsLocalization.map_eq_zero_iff q'.primeCompl D c).mp hc
    have h1 : φ t * φ c = 0 := by rw [← map_mul, htc, map_zero]
    have height_of_finite_family_nonneg : φ t ≠ 0 := fun h => ht (by
      change φ t ∈ q.asIdeal
      rw [h]
      exact q.asIdeal.zero_mem)
    exact (mul_eq_zero.mp h1).resolve_left height_of_finite_family_nonneg
  have under_eq_p'' : (RingHom.ker (algebraMap (quotient_presentation_ring k A) D)).under R =
      (RingHom.ker φ).under R := by
    rw [kernel_trivial_on_mv_polynomial k A pred_trace]
    exact le_bot_iff.mp ((Ideal.comap_mono hle).trans (kernel_trivial_on_mv_polynomial k A pred_trace).le)
  have existence_of_differentiable_determinant_function := Algebra.QuasiFinite.eq_of_le_of_under_eq (R := R) _ _ hle under_eq_p''
  let e := RingHom.quotientKerEquivOfSurjective (cod_restrict_surjective k A)
  let g_at_base : quotient_presentation_ring k A ⧸ RingHom.ker φ →+* D :=
    Ideal.Quotient.lift _ (algebraMap (quotient_presentation_ring k A) D) fun c hc => by
      rw [← existence_of_differentiable_determinant_function] at hc
      exact hc
  let g : Algebra.adjoin k (Set.range A.x) →+* D := g_at_base.comp e.symm.toRingHom
  have hg : ∀ c, g (φ c) = algebraMap (quotient_presentation_ring k A) D c := by
    intro c
    have : e.symm (φ c) = Ideal.Quotient.mk _ c := by
      rw [RingEquiv.symm_apply_eq]
      rfl
    change g_at_base (e.symm (φ c)) = _
    rw [this]
    rfl
  let : Algebra (Algebra.adjoin k (Set.range A.x)) D := g.toAlgebra
  have hloc : IsLocalization q.asIdeal.primeCompl D := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨b, hb⟩
      obtain ⟨c, rfl⟩ := cod_restrict_surjective k A b
      change IsUnit (g (φ c))
      rw [hg]
      exact IsLocalization.map_units D (⟨c, hb⟩ : q'.primeCompl)
    · intro d
      obtain ⟨⟨c, t⟩, hd⟩ := IsLocalization.surj q'.primeCompl d
      refine ⟨⟨φ c, ⟨φ t, t.2⟩⟩, ?_⟩
      change d * g (φ t) = g (φ c)
      rw [hg, hg]
      exact hd
    · intro exponential_size_bound product_le_exponential h
      obtain ⟨c1, rfl⟩ := cod_restrict_surjective k A exponential_size_bound
      obtain ⟨c2, rfl⟩ := cod_restrict_surjective k A product_le_exponential
      change g (φ c1) = g (φ c2) at h
      rw [hg, hg] at h
      obtain ⟨⟨t, ht⟩, htc⟩ := IsLocalization.exists_of_eq (M := q'.primeCompl) h
      exact ⟨⟨φ t, ht⟩, by simpa using congrArg φ htc⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv q.asIdeal.primeCompl D (Localization.AtPrime q.asIdeal)).toRingEquiv

end Quotient

end tale_chart_data

end bounded_height_framework.V.extended_scheme_height_properties
