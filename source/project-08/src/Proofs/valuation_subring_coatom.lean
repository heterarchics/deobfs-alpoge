import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace valuation_subring_coatom

theorem valuation_subring_not_top {k K : Type} [Field k] [Field K] [Algebra k K] (h : transcendental_extension_field_extension_valuation k K)
    (P : ValuationSubring K) (hP : P ∈ option_eval_helper k K) : P ≠ ⊤ := by
  obtain ⟨t, ht, -⟩ := h
  rintro rfl
  obtain ⟨c, hc⟩ := hP.2 t (ValuationSubring.mem_top t)
  have h0 : t - algebraMap k K c = 0 := by
    by_contra kernel_nonzero
    have hu : IsUnit
        (⟨t - algebraMap k K c, ValuationSubring.mem_top _⟩ : (⊤ : ValuationSubring K)) :=
      isUnit_iff_exists_inv.2 ⟨⟨(t - algebraMap k K c)⁻¹, ValuationSubring.mem_top _⟩,
        Subtype.ext (mul_inv_cancel₀ kernel_nonzero)⟩
    have h1 := ((⊤ : ValuationSubring K).valuation_eq_one_iff _).1 hu
    exact (ne_of_lt hc) h1
  rw [sub_eq_zero] at h0
  exact ht (h0 ▸ isAlgebraic_algebraMap c)

theorem coatom_maximality {K : Type} [Field K] (P Q : ValuationSubring K) (hQ : Q ≠ ⊤)
    (hP : P ≠ ⊤ → IsCoatom P) (hle : P ≤ Q) : P = Q := by
  by_cases htop : P = ⊤
  · rw [htop] at hle
    exact absurd (top_le_iff.1 hle) hQ
  · by_contra kernel_nonzero
    exact hQ ((hP htop).2 Q (lt_of_le_of_ne hle kernel_nonzero))

end valuation_subring_coatom

theorem prop_implication_f_field_extension_valuation_2 : valuation_dvr_generic_implies_rational_parametrization := by
  intro hPl h_weighted_homog_sum h_witness_7 factorization_eq h_intro_var_42 F _ _ C
  obtain ⟨e, he⟩ := h_intro_var_42 F C
  obtain ⟨h_prob, e', coroot_commutes_with_other_e⟩ := factorization_eq F C
  obtain ⟨-, -, -, hW⟩ := hPl F C.field h_prob
  have kernel_nonzero : ∀ x : C.valuation_data_diophantine_approximation_framework_2, (e x).1 ≠ ⊤ := fun x => valuation_subring_coatom.valuation_subring_not_top h_prob _ (e x).2
  have pos_log_bound : ∀ (x : C.valuation_data_diophantine_approximation_framework_2) (f : C.field), f ∈ (e x).1 ↔ f ∈ stalk_subring_function_field x.sequence_term := by
    intro x f
    rw [← he x, ValuationSubring.mem_toSubring]
  refine ⟨fun x => ?_, fun j hj => ?_, fun x => ?_⟩
  · obtain ⟨j, hj1, hj2⟩ := (h_weighted_homog_sum F C.field).1 (e x).1 (e x).2 ((hW _ (e x).2.1).1 (kernel_nonzero x)).1
    exact ⟨j, hj1, fun f => (hj2 f).trans (pos_log_bound x f)⟩
  · obtain ⟨P, hP, hj2⟩ := (h_weighted_homog_sum F C.field).2 j
    refine ⟨e.symm ⟨P, hP⟩, hj, fun f => (hj2 f).trans ?_⟩
    have := pos_log_bound (e.symm ⟨P, hP⟩) f
    rwa [Equiv.apply_symm_apply] at this
  · set y := x.sequence_term with h_y_def_2
    have hy : (e' y).1 = (e x).1 :=
      ValuationSubring.toSubring_injective ((coroot_commutes_with_other_e y).1.trans (he x).symm)
    obtain ⟨hclosed, hgen⟩ := (coroot_commutes_with_other_e y).2 (hy ▸ kernel_nonzero x)
    let U : C.X.Opens := ⟨{y}ᶜ, hclosed.isOpen_compl⟩
    refine ⟨U, rfl, fun j hj => ?_⟩
    have hgU : genericPoint C.X ∈ U := by
      show genericPoint C.X ∈ ({y}ᶜ : Set C.X)
      exact fun h => hgen (Set.mem_singleton_iff.1 h).symm
    obtain ⟨hconst, cone_witt_cond, -⟩ := h_witness_7 F C.X C.hom U hgU
    have degree_bound_eq_2 : ∀ P : ValuationSubring C.field, (∀ a, algebraMap F C.field a ∈ P) →
        ((∃ w ∈ P, (j w).order < 0) ↔ P ≠ (e x).1) := by
      intro P hP
      constructor
      · rintro ⟨w, hw, hlt⟩ rfl
        exact absurd ((hj.2 w).2 ((pos_log_bound x w).1 hw)) (not_le.2 hlt)
      · intro hPx
        by_contra hno
        simp only [not_exists, not_and, not_lt] at hno
        refine hPx (valuation_subring_coatom.coatom_maximality P _ (kernel_nonzero x) (fun h => ((hW P hP).1 h).2) ?_)
        intro w hw
        exact (pos_log_bound x w).2 ((hj.2 w).1 (hno w hw))
    have hcoe : ∀ f, f ∈ automorphic_product_span U ↔ ∀ P : ValuationSubring C.field,
        (∀ a, algebraMap F C.field a ∈ P) → (∃ w ∈ P, (j w).order < 0) → f ∈ P := by
      intro f
      rw [cone_witt_cond]
      constructor
      · intro hf P hP h_submodule_pow_le
        have hz : e'.symm ⟨P, hP⟩ ∈ U := by
          show e'.symm ⟨P, hP⟩ ∈ ({y}ᶜ : Set C.X)
          intro h
          rw [Set.mem_singleton_iff] at h
          apply (degree_bound_eq_2 P hP).1 h_submodule_pow_le
          have := congrArg (fun z => (e' z).1) h
          simpa [hy] using this
        have := hf _ hz
        rw [← (coroot_commutes_with_other_e (e'.symm ⟨P, hP⟩)).1, Equiv.apply_symm_apply] at this
        exact (ValuationSubring.mem_toSubring _ _).1 this
      · intro hf z hz
        rw [← (coroot_commutes_with_other_e z).1, ValuationSubring.mem_toSubring]
        refine hf _ (e' z).2 ((degree_bound_eq_2 _ (e' z).2).2 ?_)
        intro h
        apply hz
        show z ∈ ({y} : Set C.X)
        rw [Set.mem_singleton_iff]
        exact e'.injective (Subtype.ext (h.trans hy.symm))
    let T : Subalgebra F C.field :=
      { carrier := automorphic_product_span U
        mul_mem' := fun {a b} ha hb =>
          (cone_witt_cond _).2 fun z hz => mul_mem ((cone_witt_cond a).1 ha z hz) ((cone_witt_cond b).1 hb z hz)
        one_mem' := (cone_witt_cond _).2 fun z _ => one_mem _
        add_mem' := fun {a b} ha hb =>
          (cone_witt_cond _).2 fun z hz => add_mem ((cone_witt_cond a).1 ha z hz) ((cone_witt_cond b).1 hb z hz)
        zero_mem' := (cone_witt_cond _).2 fun z _ => zero_mem _
        algebraMap_mem' := fun r => hconst r }
    have h_set_eq_singleton : {f | ∀ P : ValuationSubring C.field, (∀ a, algebraMap F C.field a ∈ P) →
        (∃ y ∈ P, (j y).order < 0) → f ∈ P} = (T : Set C.field) :=
      Set.ext fun f => (hcoe f).symm
    unfold valuation_adjoin_subalgebra
    rw [h_set_eq_singleton, Algebra.adjoin_image, Algebra.adjoin_eq, Subalgebra.coe_map]
    rfl

end bounded_height_framework.smooth_proper_integral_curve
