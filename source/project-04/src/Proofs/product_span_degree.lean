import Proofs.hypothesis_chain_props

noncomputable section

open Set

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure

open bounded_height_framework.V.extended_scheme_height_properties
open main_multivariable_approximation (valuation_dominance_condition_main_multivariable_approximation)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

section Products

variable (k) {m : ℕ} (x : Fin m → K)

private def product_span_submodule_discriminant_height_main (E : ℕ) : Submodule k K :=
  Submodule.span k (range fun f : Fin E → Fin m => ∏ l, x (f l))

private def pad_with_one (E : ℕ) {J : Type} (b : J → Fin m) (t : J → K) : (Fin E → Fin m) ⊕ J → K :=
  Sum.elim (fun f => ∏ l, x (f l)) fun j => x (b j) ^ E * t j

variable {k x}

private lemma product_in_degree_set {E : ℕ} (f : Fin E → Fin m) : ∏ l, x (f l) ∈ product_span_submodule_discriminant_height_main k x E :=
  Submodule.subset_span ⟨f, rfl⟩

private lemma mul_degree_additivity {E F : ℕ} {u v : K} (hu : u ∈ product_span_submodule_discriminant_height_main k x E)
    (fatou_component : v ∈ product_span_submodule_discriminant_height_main k x F) : u * v ∈ product_span_submodule_discriminant_height_main k x (E + F) := by
  have h := Submodule.mul_mem_mul hu fatou_component
  rw [product_span_submodule_discriminant_height_main, product_span_submodule_discriminant_height_main, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨f, rfl⟩, _, ⟨g, rfl⟩, rfl⟩
  exact ⟨Fin.append f g, by simp [Fin.prod_univ_add]⟩

private lemma power_in_degree_set (i : Fin m) (E : ℕ) : x i ^ E ∈ product_span_submodule_discriminant_height_main k x E := by
  simpa using product_in_degree_set (k := k) (x := x) (fun _ : Fin E => i)

private lemma one_in_degree_zero : (1 : K) ∈ product_span_submodule_discriminant_height_main k x 0 := by
  simpa using product_in_degree_set (k := k) (x := x) (Fin.elim0 : Fin 0 → Fin m)

private lemma power_mul_degree_monotone {i : Fin m} {t : K} {e E : ℕ}
    (h : x i ^ e * t ∈ product_span_submodule_discriminant_height_main k x e) (hle : e ≤ E) : x i ^ E * t ∈ product_span_submodule_discriminant_height_main k x E := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  have := mul_degree_additivity (power_in_degree_set (k := k) (x := x) i c) h
  rwa [← mul_assoc, ← pow_add, add_comm c e] at this

end Products

private lemma exists_exponent_for_localization (Y : presentation_data_descent_data_frobenius_lifting k K) (b : Fin (Y.M + 1)) {t : K}
    (ht : t ∈ Y.invert_coordinate b) : ∃ e, ∀ E, e ≤ E → Y.x b ^ E * t ∈ product_span_submodule_discriminant_height_main k Y.x E := by
  suffices ∃ e, Y.x b ^ e * t ∈ product_span_submodule_discriminant_height_main k Y.x e from
    this.imp fun e he E hE => power_mul_degree_monotone he hE
  rw [presentation_data_descent_data_frobenius_lifting.invert_coordinate] at ht
  induction ht using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    refine ⟨1, ?_⟩
    have h : Y.x b ^ 1 * (Y.x i / Y.x b) = Y.x i ^ 1 := by field_simp [Y.x_ne b]
    rw [h]
    exact power_in_degree_set i 1
  | algebraMap r =>
    refine ⟨0, ?_⟩
    rw [pow_zero, one_mul, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r one_in_degree_zero
  | add u v _ _ hu fatou_component =>
    obtain ⟨e, he⟩ := hu
    obtain ⟨e', coroot_commutes_with_other_e⟩ := fatou_component
    refine ⟨e + e', ?_⟩
    rw [mul_add]
    exact add_mem (power_mul_degree_monotone he (Nat.le_add_right _ _))
      (power_mul_degree_monotone coroot_commutes_with_other_e (Nat.le_add_left _ _))
  | mul u v _ _ hu fatou_component =>
    obtain ⟨e, he⟩ := hu
    obtain ⟨e', coroot_commutes_with_other_e⟩ := fatou_component
    refine ⟨e + e', ?_⟩
    convert mul_degree_additivity he coroot_commutes_with_other_e using 1
    ring

private lemma div_power_in_localization (Y : presentation_data_descent_data_frobenius_lifting k K) (c : Fin (Y.M + 1)) {E : ℕ} {v : K}
    (fatou_component : v ∈ product_span_submodule_discriminant_height_main k Y.x E) : v / Y.x c ^ E ∈ Y.invert_coordinate c := by
  induction fatou_component using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨f, rfl⟩ := hu
    rw [← Fin.prod_const, ← Finset.prod_div_distrib]
    exact prod_mem fun l _ => Algebra.subset_adjoin ⟨f l, rfl⟩
  | zero => simp
  | add u v _ _ hu fatou_component => rw [add_div]; exact add_mem hu fatou_component
  | smul r u _ hu => rw [smul_div_assoc]; exact Subalgebra.smul_mem _ hu r

private lemma subalgebra_le_adjoin (A : Subalgebra k K) (s : K) : A ≤ adjoin_inverse_eval A s :=
  fun _ h => Algebra.subset_adjoin (mem_insert_of_mem _ h)

private lemma cone_contains_inverse (A : Subalgebra k K) (s : K) : s⁻¹ ∈ adjoin_inverse_eval A s :=
  Algebra.subset_adjoin (mem_insert _ _)

private lemma adjoin_ratio_eq_localization (Y : presentation_data_descent_data_frobenius_lifting k K) {E : ℕ} {J : Type} (b : J → Fin (Y.M + 1))
    (t : J → K) (total_coeff_degree : ∀ j, Y.x (b j) ^ E * t j ∈ product_span_submodule_discriminant_height_main k Y.x E) (j : J) (main_theorem_conjugation_vanishing : t j ≠ 0) :
    Algebra.adjoin k (range fun i => pad_with_one Y.x (E + 1) b t i / pad_with_one Y.x (E + 1) b t (Sum.inr j)) =
      adjoin_inverse_eval (Y.invert_coordinate (b j)) (t j) := by
  set σ := pad_with_one Y.x (E + 1) b t (Sum.inr j)
  have hσ : σ = Y.x (b j) ^ (E + 1) * t j := rfl
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have key : ∀ v ∈ product_span_submodule_discriminant_height_main k Y.x (E + 1), v / σ ∈ adjoin_inverse_eval (Y.invert_coordinate (b j)) (t j) := by
      intro v fatou_component
      rw [hσ, div_mul_eq_div_div, div_eq_mul_inv (v / _)]
      exact mul_mem (subalgebra_le_adjoin _ _ (div_power_in_localization Y (b j) fatou_component)) (cone_contains_inverse _ _)
    rcases i with f | j'
    · exact key _ (product_in_degree_set _)
    · exact key _ (power_mul_degree_monotone (total_coeff_degree j') (Nat.le_succ E))
  · set R := Algebra.adjoin k (range fun i => pad_with_one Y.x (E + 1) b t i / σ)
    have key : ∀ v ∈ product_span_submodule_discriminant_height_main k Y.x (E + 1), v / σ ∈ R := by
      intro v fatou_component
      induction fatou_component using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨f, rfl⟩ := hu
        exact Algebra.subset_adjoin ⟨Sum.inl f, rfl⟩
      | zero => simp
      | add u v _ _ hu fatou_component => rw [add_div]; exact add_mem hu fatou_component
      | smul r u _ hu => rw [smul_div_assoc]; exact Subalgebra.smul_mem _ hu r
    have eventually_near_zero_2 : Y.invert_coordinate (b j) ≤ R := by
      rw [presentation_data_descent_data_frobenius_lifting.invert_coordinate, Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have h := key _ (add_comm E 1 ▸ mul_degree_additivity (power_in_degree_set (k := k) i 1) (total_coeff_degree j))
      have e : Y.x i ^ 1 * (Y.x (b j) ^ E * t j) / σ = Y.x i / Y.x (b j) := by
        rw [hσ]
        field_simp [Y.x_ne (b j), main_theorem_conjugation_vanishing]
        ring
      rwa [e] at h
    rw [adjoin_inverse_eval, Algebra.adjoin_le_iff]
    rintro _ (rfl | hu)
    · have e : Y.x (b j) ^ (E + 1) / σ = (t j)⁻¹ := by
        rw [hσ]
        field_simp [Y.x_ne (b j), main_theorem_conjugation_vanishing]
      have h := key _ (power_in_degree_set (k := k) (b j) (E + 1))
      rwa [e] at h
    · exact eventually_near_zero_2 hu

private lemma valuation_div_bound_discriminant_height_main (O : ValuationSubring K) {u v : K} (fatou_component : v ≠ 0)
    (h : u / v ∈ O) : O.valuation u ≤ O.valuation v := by
  have h1 := (O.valuation_le_one_iff _).2 h
  calc O.valuation u = O.valuation (u / v) * O.valuation v := by
        rw [← map_mul, div_mul_cancel₀ _ fatou_component]
    _ ≤ 1 * O.valuation v := mul_le_mul_left h1 _
    _ = O.valuation v := one_mul _

private lemma exists_element_in_valuation (Y : presentation_data_descent_data_frobenius_lifting k K) (F : ∀ b, Finset (Y.invert_coordinate b))
    (hF : ∀ b, Ideal.span (F b : Set (Y.invert_coordinate b)) = ⊤) (O : ValuationSubring K)
    (hO : ∀ a : k, algebraMap k K a ∈ O) : ∃ b, ∃ t ∈ F b, ∀ u ∈ adjoin_inverse_eval (Y.invert_coordinate b) t, u ∈ O := by
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (Y.x i))
    Finset.univ_nonempty
  let O' : Subalgebra k K := { O.toSubring with algebraMap_mem' := hO }
  have eventually_near_zero_2 : Y.invert_coordinate c ≤ O' := by
    rw [presentation_data_descent_data_frobenius_lifting.invert_coordinate, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    show Y.x i / Y.x c ∈ O
    have hc0 : O.valuation (Y.x c) ≠ 0 := (Valuation.ne_zero_iff _).2 (Y.x_ne c)
    rw [← O.valuation_le_one_iff]
    calc O.valuation (Y.x i / Y.x c) = O.valuation (Y.x i) * (O.valuation (Y.x c))⁻¹ := by
          rw [map_div₀, div_eq_mul_inv]
      _ ≤ O.valuation (Y.x c) * (O.valuation (Y.x c))⁻¹ :=
          mul_le_mul_left (hc i (Finset.mem_univ _)) _
      _ = 1 := mul_inv_cancel₀ hc0
  have hunit : ∃ t ∈ F c, O.valuation (t : K) = 1 := by
    by_contra! hno
    let φ : Y.invert_coordinate c →+* O :=
      { toFun := fun u => ⟨u, eventually_near_zero_2 u.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hle : Ideal.span (F c : Set (Y.invert_coordinate c)) ≤ (IsLocalRing.maximalIdeal O).comap φ := by
      rw [Ideal.span_le]
      intro t ht
      show φ t ∈ IsLocalRing.maximalIdeal O
      rw [ValuationSubring.valuation_lt_one_iff]
      exact lt_of_le_of_ne (O.valuation_le_one (φ t)) (hno t ht)
    rw [hF c] at hle
    have h1 : φ 1 ∈ IsLocalRing.maximalIdeal O := hle Submodule.mem_top
    rw [map_one] at h1
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨t, ht, fatou_component⟩ := hunit
  refine ⟨c, t, ht, fun u hu => ?_⟩
  have hle : adjoin_inverse_eval (Y.invert_coordinate c) t ≤ O' := by
    rw [adjoin_inverse_eval, Algebra.adjoin_le_iff]
    rintro _ (rfl | hv')
    · show (t : K)⁻¹ ∈ O
      rw [← O.valuation_le_one_iff, map_inv₀, fatou_component, inv_one]
    · exact eventually_near_zero_2 hv'
  exact hle hu

private lemma fintype_equiv_fin_succ {ι : Type} [Fintype ι] (i₀ : ι) :
    ∃ (M : ℕ) (τ : ι ≃ Fin (M + 1)), τ i₀ = 0 := by
  have h : Fintype.card ι = Fintype.card ι - 1 + 1 :=
    (Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨i₀⟩)).symm
  let τ₀ : ι ≃ Fin (Fintype.card ι - 1 + 1) := (Fintype.equivFin ι).trans (finCongr h)
  exact ⟨_, τ₀.trans (Equiv.swap (τ₀ i₀) 0), by simp⟩

theorem property_discriminant_height_main_5 : property_discriminant_height_main_2 := by
  intro k K _ _ _ Y P hP
  classical
  have htop : ∀ b, Ideal.span {s : Y.invert_coordinate b | (s : K) ≠ 0 ∧ P (adjoin_inverse_eval (Y.invert_coordinate b) s)} = ⊤ := by
    intro b
    by_contra kernel_nonzero
    obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ kernel_nonzero
    obtain ⟨s, hs, hPs⟩ := hP b ⟨q, hq.isPrime⟩ hq
    refine hs (hle (Ideal.subset_span ⟨fun h0 => hs ?_, hPs⟩))
    rw [show s = 0 from Subtype.ext h0]
    exact q.zero_mem
  choose F closure_image_x h_monomial_bound using fun b => (Ideal.span_eq_top_iff_finite _).1 (htop b)
  choose deg total_coeff_degree using fun b (t : Y.invert_coordinate b) => exists_exponent_for_localization Y b t.2
  set E := ∑ b, ∑ t ∈ F b, deg b t
  have h_deg_le_e : ∀ b, ∀ t ∈ F b, deg b t ≤ E := fun b t ht =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht).trans
      (Finset.single_le_sum (f := fun b => ∑ t ∈ F b, deg b t) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ b))
  let J := Σ b, {t // t ∈ F b}
  let w := pad_with_one Y.x (E + 1) (fun j : J => j.1) fun j => (j.2.1 : K)
  have kernel_nonzero : ∀ j : J, (j.2.1 : K) ≠ 0 := fun j => (closure_image_x j.1 j.2.2).1
  have h_ratio_in_oval : ∀ j : J,
      Algebra.adjoin k (range fun i => w i / w (Sum.inr j)) = adjoin_inverse_eval (Y.invert_coordinate j.1) j.2.1 :=
    fun j => adjoin_ratio_eq_localization Y _ _ (fun j => total_coeff_degree _ _ _ (h_deg_le_e _ _ j.2.2)) j (kernel_nonzero j)
  have hσ : ∀ j : J, w (Sum.inr j) ≠ 0 := fun j => mul_ne_zero (pow_ne_zero _ (Y.x_ne _)) (kernel_nonzero j)
  obtain ⟨M', τ, hτ⟩ := fintype_equiv_fin_succ (ι := (Fin (E + 1) → Fin (Y.M + 1)) ⊕ J)
    (Sum.inl fun _ => 0)
  have h_tendsto_10 : ∀ j, τ.symm (τ (Sum.inr j)) = Sum.inr j := fun j => τ.symm_apply_apply _
  refine ⟨M', Fintype.card J, w ∘ τ.symm, fun j => τ (Sum.inr ((Fintype.equivFin J).symm j)),
    ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, ← hτ, τ.symm_apply_apply]
    simp [w, pad_with_one, Y.x_zero]
  · have hrange : range (w ∘ τ.symm) = range w := EquivLike.range_comp w τ.symm
    rw [hrange, eq_top_iff, ← Y.adjoin_eq_top_3]
    refine IntermediateField.adjoin.mono _ _ _ ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨Sum.inl (Fin.cons i fun _ => 0), ?_⟩
    simp [w, pad_with_one, Fin.prod_univ_succ, Y.x_zero]
  · intro i O hO
    obtain ⟨b, t, ht, hsub⟩ := exists_element_in_valuation Y F h_monomial_bound O hO
    refine ⟨Fintype.equivFin J ⟨b, t, ht⟩, ?_⟩
    simp only [Function.comp_apply, Equiv.symm_apply_apply, h_tendsto_10]
    refine valuation_div_bound_discriminant_height_main O (hσ _) (hsub _ ?_)
    rw [← h_ratio_in_oval ⟨b, t, ht⟩]
    exact Algebra.subset_adjoin ⟨τ.symm i, rfl⟩
  · intro j
    simp only [Function.comp_apply, h_tendsto_10]
    refine ⟨hσ _, ?_⟩
    have hr : ratio_field_of_valuation_conditions k (w ∘ τ.symm) (w (Sum.inr ((Fintype.equivFin J).symm j))) =
        Algebra.adjoin k (range fun i => w i / w (Sum.inr ((Fintype.equivFin J).symm j))) := by
      rw [ratio_field_of_valuation_conditions]
      congr 1
      exact EquivLike.range_comp (fun i => w i / w (Sum.inr ((Fintype.equivFin J).symm j))) τ.symm
    rw [hr, h_ratio_in_oval]
    exact (closure_image_x _ ((Fintype.equivFin J).symm j).2.2).2

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
