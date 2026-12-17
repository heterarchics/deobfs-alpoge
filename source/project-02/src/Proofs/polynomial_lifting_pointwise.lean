module
public import Proofs.bounded_subring_height
public import Proofs.monic_coeff_predicate
public import Proofs.resultant_charpoly_norm

@[expose] public section

noncomputable section

open Polynomial NumberField
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace bounded_subring_linear_recurrence_and_polynomial_bounds

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

theorem ring_homomorphism_family_jointly_injective : jointly_injective_family fun o => (gen_element_of_index_schanuel_main_existence o : bounded_subring_linear_recurrence_and_polynomial_bounds F H →+* F o) := by
  intro r hr
  exact Subtype.ext (funext hr)

private theorem coeff_of_scaled_monomial_in_ultrametric_ring (P D : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X]) (s : Ω → ℕ) (i : ℕ) :
    (fun o => (X ^ s o * (C (D.map (gen_element_of_index_schanuel_main_existence o)).leadingCoeff⁻¹ * P.map (gen_element_of_index_schanuel_main_existence o))).coeff i) ∈
      bounded_subring_linear_recurrence_and_polynomial_bounds F H := by
  refine select_bounded (α := Fin (P.natDegree + 1) × Fin (D.natDegree + 1))
    (fun index_map_fin2_to_fin7 => ⟨fun o => (P.coeff index_map_fin2_to_fin7.1).1 o * ((D.coeff index_map_fin2_to_fin7.2).1 o)⁻¹,
      (bounded_subring_linear_recurrence_and_polynomial_bounds F H).mul_mem (P.coeff index_map_fin2_to_fin7.1).2 (inverse_in_R (D.coeff index_map_fin2_to_fin7.2).2)⟩) fun o => ?_
  rw [coeff_X_pow_mul', coeff_C_mul, coeff_map]
  split_ifs with h
  · by_cases hk : i - s o ≤ P.natDegree
    · refine Or.inr ⟨(⟨i - s o, Nat.lt_succ_of_le hk⟩,
        ⟨(D.map (gen_element_of_index_schanuel_main_existence o)).natDegree, Nat.lt_succ_of_le natDegree_map_le⟩), ?_⟩
      rw [leadingCoeff, coeff_map, mul_comm]
      rfl
    · exact Or.inl (by rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hk), map_zero, mul_zero])
  · exact Or.inl rfl

private theorem natDegree_bound_scaled_monomial (P : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X]) (o : Ω) (s : ℕ) (a : F o) :
    (X ^ s * (C a * P.map (gen_element_of_index_schanuel_main_existence o))).natDegree ≤ s + P.natDegree :=
  natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le _) ((natDegree_C_mul_le _ _).trans natDegree_map_le))

private theorem monic_normalization_in_span {K : Type} [Field K] {p : K[X]} (hp : p ≠ 0) {N : ℕ} (hN : p.natDegree ≤ N) :
    coeff_one_and_degree_le N (X ^ (N - p.natDegree) * (C p.leadingCoeff⁻¹ * p)) := by
  have hc : p.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.2 hp)
  have hm : (C p.leadingCoeff⁻¹ * p).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hp))
  refine monic_degree_eq_implies_coeff_one ((monic_X_pow _).mul hm) ?_
  rw [(monic_X_pow _).natDegree_mul hm, natDegree_X_pow, natDegree_C_mul hc]
  omega

theorem local_representation_via_evaluation (D P : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X]) (hD : ∀ o, D.map (gen_element_of_index_schanuel_main_existence o) ≠ 0) (Q : ∀ o, (F o)[X])
    (hQ : ∀ o, Q o * D.map (gen_element_of_index_schanuel_main_existence o) = P.map (gen_element_of_index_schanuel_main_existence o)) :
    ∃ q : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X], ∀ o, q.map (gen_element_of_index_schanuel_main_existence o) = Q o := by
  set s : Ω → ℕ := fun o => D.natDegree - (D.map (gen_element_of_index_schanuel_main_existence o)).natDegree
  have h_r_a_bound : ∀ o, coeff_one_and_degree_le D.natDegree (X ^ s o * (C (D.map (gen_element_of_index_schanuel_main_existence o)).leadingCoeff⁻¹ * D.map (gen_element_of_index_schanuel_main_existence o))) :=
    fun o => monic_normalization_in_span (hD o) natDegree_map_le
  obtain ⟨D', -, hD'⟩ := exists_polynomial_lift
    (fun o => X ^ s o * (C (D.map (gen_element_of_index_schanuel_main_existence o)).leadingCoeff⁻¹ * D.map (gen_element_of_index_schanuel_main_existence o))) _ (fun o => (h_r_a_bound o).2)
    (coeff_of_scaled_monomial_in_ultrametric_ring D D s)
  obtain ⟨P', -, hP'⟩ := exists_polynomial_lift
    (fun o => X ^ s o * (C (D.map (gen_element_of_index_schanuel_main_existence o)).leadingCoeff⁻¹ * P.map (gen_element_of_index_schanuel_main_existence o))) (D.natDegree + P.natDegree)
    (fun o => (natDegree_bound_scaled_monomial P o (s o) _).trans (Nat.add_le_add_right (Nat.sub_le _ _) _)) (coeff_of_scaled_monomial_in_ultrametric_ring P D s)
  have h_nat_degree_bound_3 : coeff_one_and_degree_le D.natDegree D' := ring_homomorphism_family_jointly_injective.degree_le_bounded_by_family fun o => by
    rw [hD']
    exact h_r_a_bound o
  refine ⟨P' /ₘ D', fun o => ?_⟩
  rw [map_divByMonic _ h_nat_degree_bound_3.pad_with_N, hD', hP', ← hQ o,
    show ∀ a b c d : (F o)[X], a * (b * (c * d)) = a * (b * d) * c from fun _ _ _ _ => by ring,
    mul_divByMonic_cancel_left _ (h_r_a_bound o).pad_with_N]

theorem exists_polynomial_with_predicate (D : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X]) (hD : ∀ o, D.map (gen_element_of_index_schanuel_main_existence o) ≠ 0) :
    ∃ l : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X], product_coeff_one D.natDegree l D := by
  set s : Ω → ℕ := fun o => D.natDegree - (D.map (gen_element_of_index_schanuel_main_existence o)).natDegree
  obtain ⟨l, -, hl⟩ := exists_polynomial_lift
    (fun o => X ^ s o * (C (D.map (gen_element_of_index_schanuel_main_existence o)).leadingCoeff⁻¹ * (1 : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X]).map (gen_element_of_index_schanuel_main_existence o)))
    (D.natDegree + (1 : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X]).natDegree)
    (fun o => (natDegree_bound_scaled_monomial 1 o (s o) _).trans (Nat.add_le_add_right (Nat.sub_le _ _) _)) (coeff_of_scaled_monomial_in_ultrametric_ring 1 D s)
  refine ⟨l, ring_homomorphism_family_jointly_injective.divisibility_by_family fun o => ?_⟩
  unfold product_coeff_one
  rw [hl, Polynomial.map_one, mul_one, mul_assoc]
  exact (monic_normalization_in_span (hD o) natDegree_map_le).1

private theorem resultant_nonvanishing_pointwise {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]
    {x y : ∀ o, K o} {n : ℕ} {G : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X][Y]} (hG : coeff_one_and_degree_le n G)
    (hxy : ∀ o, transcendental_pair_structure (x o) (y o) (G.map (mapRingHom (gen_element_of_index_schanuel_main_existence o)))) (D : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X][Y])
    (hD : ∀ o, aevalAeval (x o) (y o) (D.map (mapRingHom (gen_element_of_index_schanuel_main_existence o))) ≠ 0) (o : Ω) :
    (resultant G D n D.natDegree).map (gen_element_of_index_schanuel_main_existence o) ≠ 0 := by
  have := (hxy o).power_basis_setup_finite_dim
  have hnorm := (hxy o).aeval_resultant_eq_norm (D.map (mapRingHom (gen_element_of_index_schanuel_main_existence o))) natDegree_map_le
  rw [(hG.map _).nat_degree_equals_A_degree, resultant_map_map, coe_mapRingHom] at hnorm
  intro h0
  rw [h0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hnorm
  exact hD o hnorm

theorem exists_global_polynomial_lifting_pointwise_remainder {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o} {n : ℕ}
    (hn : 0 < n) {G : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X][Y]} (hG : coeff_one_and_degree_le n G)
    (hxy : ∀ o, transcendental_pair_structure (x o) (y o) (G.map (mapRingHom (gen_element_of_index_schanuel_main_existence o)))) (D E : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X][Y])
    (hD : ∀ o, aevalAeval (x o) (y o) (D.map (mapRingHom (gen_element_of_index_schanuel_main_existence o))) ≠ 0) (Q : ∀ o, (F o)[X][Y])
    (total_coeff_degree : ∀ o, (Q o).degree < n)
    (hQ : ∀ o, aevalAeval (x o) (y o) (Q o * D.map (mapRingHom (gen_element_of_index_schanuel_main_existence o)) - E.map (mapRingHom (gen_element_of_index_schanuel_main_existence o))) = 0) :
    ∃ q : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X][Y], ∀ o, q.map (mapRingHom (gen_element_of_index_schanuel_main_existence o)) = Q o := by
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G D hG.2 le_rfl (Or.inl hn.ne')
  have hr := resultant_nonvanishing_pointwise hG hxy D hD
  have key : ∀ o, Q o * C ((resultant G D n D.natDegree).map (gen_element_of_index_schanuel_main_existence o)) =
      ((E * q) %ₘ G).map (mapRingHom (gen_element_of_index_schanuel_main_existence o)) := by
    intro o
    have h_order_monotone : (G.map (mapRingHom (gen_element_of_index_schanuel_main_existence o))).Monic := (hG.map _).pad_with_N
    rw [map_modByMonic _ hG.pad_with_N]
    refine sub_eq_zero.1 ((hxy o).power_basis_linear_independence ?_ ?_)
    · rw [(hG.map _).nat_degree_equals_A_degree]
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul_C (hr o)]
        exact total_coeff_degree o
      · exact (degree_modByMonic_lt _ h_order_monotone).trans_eq
          (by rw [degree_eq_natDegree h_order_monotone.ne_zero, (hG.map _).nat_degree_equals_A_degree])
    · have h_min_spec := (hxy o).aeval_eq_zero
      have h_log_height_nonneg_2 := hQ o
      have hB := congrArg (fun u => aevalAeval (x o) (y o) (u.map (mapRingHom (gen_element_of_index_schanuel_main_existence o)))) hpq
      have infimum_related_value := congrArg (aevalAeval (x o) (y o))
        (modByMonic_add_div ((E * q).map (mapRingHom (gen_element_of_index_schanuel_main_existence o))) (G.map (mapRingHom (gen_element_of_index_schanuel_main_existence o))))
      simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_add, map_mul, map_sub, h_min_spec, zero_mul,
        add_zero, zero_add, coe_mapRingHom] at hB infimum_related_value h_log_height_nonneg_2 ⊢
      rw [infimum_related_value]
      linear_combination (aevalAeval (x o) (y o) (q.map (mapRingHom (gen_element_of_index_schanuel_main_existence o)))) * h_log_height_nonneg_2 -
        (aevalAeval (x o) (y o) (Q o)) * hB
  have h_deg : ∀ j, ∃ q_form_on_scaled_imaginary_element : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X], ∀ o, q_form_on_scaled_imaginary_element.map (gen_element_of_index_schanuel_main_existence o) = (Q o).coeff j := fun j =>
    local_representation_via_evaluation _ (((E * q) %ₘ G).coeff j) hr (fun o => (Q o).coeff j) fun o => by
      have := congrArg (fun u => u.coeff j) (key o)
      simpa [coeff_mul_C, coeff_map] using this
  choose q_form_on_scaled_imaginary_element q_pow_ne_zero using h_deg
  refine ⟨∑ j ∈ Finset.range n, monomial j (q_form_on_scaled_imaginary_element j), fun o => Polynomial.ext fun j => ?_⟩
  simp only [Polynomial.map_sum, Polynomial.map_monomial, finsetSum_coeff, coeff_monomial, coe_mapRingHom, q_pow_ne_zero,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hj
  · rfl
  · exact (coeff_eq_zero_of_degree_lt ((total_coeff_degree o).trans_le (by exact_mod_cast not_lt.1 hj))).symm

private theorem is_coprime_shifted_polynomial {k K : Type} [Field k] [Field K] (ι : k →+* K) (p : k[X]) {r : k[X]}
    (hr : r ≠ 0) {s : K} (hs : ∀ χ : k[X], χ.Monic → χ.eval₂ ι s ≠ 0) :
    IsCoprime (p.map ι - C s) (r.map ι) := by
  have := (AdjoinRoot.powerBasis hr).finite
  obtain ⟨χ, h_derivation_degree, hχ⟩ := IsIntegral.of_finite k (AdjoinRoot.mk r p)
  obtain ⟨u, hu⟩ : r ∣ χ.comp p := by
    rw [← AdjoinRoot.mk_eq_zero, comp, hom_eval₂]
    exact hχ
  have h_pos_expr_2 : (mapRingHom ι).comp C = C.comp ι := RingHom.ext fun a => by simp
  have e1 : (χ.map (C.comp ι)).eval (p.map ι) = r.map ι * u.map ι := by
    rw [eval_map, ← Polynomial.map_mul, ← hu, comp, ← coe_mapRingHom, hom_eval₂, h_pos_expr_2]
  have e2 : (χ.map (C.comp ι)).eval (C s) = C (χ.eval₂ ι s) := by
    rw [eval_map, hom_eval₂]
  obtain ⟨d, hd⟩ := sub_dvd_eval_sub (p.map ι) (C s) (χ.map (C.comp ι))
  rw [e1, e2] at hd
  have hc : C (χ.eval₂ ι s)⁻¹ * C (χ.eval₂ ι s) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ (hs χ h_derivation_degree), C_1]
  exact ⟨-(C (χ.eval₂ ι s)⁻¹ * d), C (χ.eval₂ ι s)⁻¹ * u.map ι, by
    linear_combination (C (χ.eval₂ ι s)⁻¹) * hd + hc⟩

private theorem resultant_linear_shift_nonzero {k : Type} [Field k] {p r : k[X]} {m d : ℕ} (hm : 0 < m)
    (hp : coeff_one_and_degree_le m p) (hr : r ≠ 0) (hd : r.natDegree ≤ d) {c e : k} (hc : c ≠ 0) :
    resultant (p.map C - C (C c * X + C e)) (r.map C) m d ≠ 0 := by
  set f : k[X][X] := p.map C - C (C c * X + C e)
  have hf : coeff_one_and_degree_le m f := by
    refine ⟨?_, (natDegree_sub_le_of_le (natDegree_map_le.trans hp.2) (natDegree_C _).le).trans
      (max_le le_rfl (Nat.zero_le _))⟩
    rw [coeff_sub, coeff_map, hp.1, map_one, coeff_C_of_ne_zero hm.ne', sub_zero]
  have hrd : (r.map C).natDegree = r.natDegree := natDegree_map_eq_of_injective C_injective _
  obtain ⟨j, rfl⟩ : ∃ j, d = (r.map C).natDegree + j := ⟨d - r.natDegree, by omega⟩
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl, hf.1, one_pow, one_mul]
  set ψ := algebraMap k[X] (FractionRing k[X])
  have hψ : Function.Injective ψ := IsFractionRing.injective _ _
  have hfm : (f.map ψ).natDegree = m := (hf.map ψ).nat_degree_equals_A_degree
  have hrm : ((r.map C).map ψ).natDegree = (r.map C).natDegree := natDegree_map_eq_of_injective hψ _
  have hcop : IsCoprime (f.map ψ) ((r.map C).map ψ) := by
    have h1 : f.map ψ = p.map (ψ.comp C) - C (ψ (C c * X + C e)) := by
      simp only [f, Polynomial.map_sub, Polynomial.map_map, map_C]
    have h2 : (r.map C).map ψ = r.map (ψ.comp C) := Polynomial.map_map _ _ _
    rw [h1, h2]
    refine is_coprime_shifted_polynomial _ p hr fun χ hχ h0 => hχ.ne_zero ?_
    rw [← hom_eval₂, ← comp, map_eq_zero_iff _ hψ] at h0
    have hX : (C c * X + C e).comp (C c⁻¹ * (X - C e)) = X := by
      simp only [add_comp, mul_comp, C_comp, X_comp]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul, sub_add_cancel]
    rw [← comp_X (p := χ), ← hX, ← comp_assoc, h0, zero_comp]
  have := resultant_ne_zero _ _ hcop
  rw [hfm, hrm, resultant_map_map] at this
  exact fun h0 => this (by rw [h0, map_zero])

theorem exists_divisibility_factorization {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o} {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) {G : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X][Y]} (hG : coeff_one_and_degree_le n G)
    (hxy : ∀ o, transcendental_pair_structure (x o) (y o) (G.map (mapRingHom (gen_element_of_index_schanuel_main_existence o)))) {π : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X]}
    (hπ : coeff_one_and_degree_le m π) {b ρ ρ' : bounded_subring_linear_recurrence_and_polynomial_bounds F H} (hρ : ρ * ρ' = 1) (E : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X][Y])
    (hE : ∀ o, aevalAeval (x o) (y o) (E.map (mapRingHom (gen_element_of_index_schanuel_main_existence o))) ≠ 0) :
    ∃ (U : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X][Y]) (D : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X]), (∀ o, D.map (gen_element_of_index_schanuel_main_existence o) ≠ 0) ∧
      G ∣ U * E - C (D.comp (C ρ' * (π - C b))) := by
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G E hG.2 le_rfl (Or.inl hn.ne')
  have hr := resultant_nonvanishing_pointwise hG hxy E hE
  set r := resultant G E n E.natDegree
  set h_poly_def_2 : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X][X] := π.map C - C (C ρ * X + C b)
  have h_finset_property : h_poly_def_2.natDegree ≤ m :=
    (natDegree_sub_le_of_le (natDegree_map_le.trans hπ.2) (natDegree_C _).le).trans (max_le le_rfl (Nat.zero_le _))
  obtain ⟨a', b', -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant h_poly_def_2 (r.map C) h_finset_property natDegree_map_le (Or.inl hm.ne')
  set w : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X] := C ρ' * (π - C b)
  set φ : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X][X] →+* (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X] := eval₂RingHom (compRingHom w) X
  have phi_eq_f_2 : ∀ s : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X], φ (s.map C) = s := fun s => by
    have : (compRingHom w).comp C = C := RingHom.ext fun a => by simp
    simp only [φ, coe_eval₂RingHom, eval₂_map, this, eval₂_C_X]
  have phi_bound : ∀ s : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X], φ (C s) = s.comp w := fun s => by
    simp [φ]
  have h_phi_eq_comp : φ h_poly_def_2 = 0 := by
    have h_one_le_rho : C ρ * C ρ' = (1 : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X]) := by rw [← C_mul, hρ, C_1]
    simp only [h_poly_def_2, map_sub, phi_eq_f_2, phi_bound, add_comp, mul_comp, C_comp, X_comp, w]
    linear_combination (-(π - C b)) * h_one_le_rho
  have hcomp : (resultant h_poly_def_2 (r.map C) m r.natDegree).comp w = r * φ b' := by
    have := congrArg φ hab
    rw [map_add, map_mul, map_mul, h_phi_eq_comp, zero_mul, zero_add, phi_eq_f_2, phi_bound] at this
    exact this.symm
  refine ⟨C (φ b') * q, resultant h_poly_def_2 (r.map C) m r.natDegree, fun o => ?_,
    ⟨-(C (φ b') * p), ?_⟩⟩
  · have hc : gen_element_of_index_schanuel_main_existence o ρ ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [← map_mul, hρ, map_one])
    have e : (resultant h_poly_def_2 (r.map C) m r.natDegree).map (gen_element_of_index_schanuel_main_existence o) =
        resultant ((π.map (gen_element_of_index_schanuel_main_existence o)).map C - C (C (gen_element_of_index_schanuel_main_existence o ρ) * X + C (gen_element_of_index_schanuel_main_existence o b)))
          ((r.map (gen_element_of_index_schanuel_main_existence o)).map C) m r.natDegree := by
      rw [← coe_mapRingHom, ← resultant_map_map]
      congr 1
      · simp [h_poly_def_2, Polynomial.map_map, mapRingHom_comp_C]
      · simp [Polynomial.map_map, mapRingHom_comp_C]
    rw [e]
    exact resultant_linear_shift_nonzero hm (hπ.map _) (hr o) natDegree_map_le hc
  · rw [hcomp, C_mul]
    linear_combination (C (φ b')) * hpq

end bounded_subring_linear_recurrence_and_polynomial_bounds

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
