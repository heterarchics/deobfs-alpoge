import Proofs.solution_existence_formula
import Proofs.poly_eval_vanishing
import Proofs.subst_rename_commute

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.number_field_height.schanuel_height_main
open MvPolynomial NumberField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.four_distinct_indices.main_conjecture_statements
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework.field_jacobian_criterion_main (shift_le_x)
open TrivSqZeroExt

private theorem eval2_triv_sq_zero_ext_fst {F κ : Type} [Field F] (y : κ → TrivSqZeroExt F F) (p : MvPolynomial κ ℤ) :
    (eval₂ (Int.castRingHom _) y p).fst = eval₂ (Int.castRingHom F) (fun k => (y k).fst) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [hp]

private theorem eval2_triv_sq_zero_ext_snd {F κ : Type} [Field F] [Fintype κ] (y : κ → TrivSqZeroExt F F) (p : MvPolynomial κ ℤ) :
    (eval₂ (Int.castRingHom _) y p).snd =
      ∑ k, (y k).snd * eval₂ (Int.castRingHom F) (fun k => (y k).fst) (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp only [eval₂_mul, eval₂_X, snd_mul, smul_eq_mul, op_smul_eq_mul, hp, eval2_triv_sq_zero_ext_fst, pderiv_mul,
      pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp only [eval₂_add, eval₂_mul, eval₂_X, apply_ite (eval₂ _ _), eval₂_zero, mul_add, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · ring

private theorem fst_decomposition {F γ ι : Type} [Field F] (c : γ → TrivSqZeroExt F F) (t : ι → TrivSqZeroExt F F)
    (θ : TrivSqZeroExt F F) (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (poly_eval_via_split_hom c t θ P).fst = poly_eval_via_split_hom (fun k => (c k).fst) (fun k => (t k).fst) θ.fst P :=
  polynomial_eval_vanishing_transfer.map_aeval_poly_commutes (fstHom F F F).toRingHom c t θ P

private theorem pderiv_sum_additivity_schanuel_height_main {κ : Type} (k : κ) (p q : Polynomial (MvPolynomial κ ℤ)) :
    ((p + q).sum fun n b => Polynomial.monomial n (pderiv k b)) =
      (p.sum fun n b => Polynomial.monomial n (pderiv k b)) + q.sum fun n b => Polynomial.monomial n (pderiv k b) :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp)

private theorem pderiv_monomial_single_x {κ : Type} (k : κ) (n : ℕ) (a : MvPolynomial κ ℤ) :
    ((Polynomial.monomial n a).sum fun n b => Polynomial.monomial n (pderiv k b)) =
      Polynomial.monomial n (pderiv k a) :=
  Polynomial.sum_monomial_index _ _ (by simp)

private theorem snd_decomposition {F γ ι : Type} [Field F] [Fintype γ] [Fintype ι] (c : γ → TrivSqZeroExt F F)
    (t : ι → TrivSqZeroExt F F) (θ : TrivSqZeroExt F F) (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (poly_eval_via_split_hom c t θ P).snd = ∑ k, (Sum.elim c t k).snd * poly_eval_via_split_hom (fun k => (c k).fst) (fun k => (t k).fst) θ.fst
      (P.sum fun n b => Polynomial.monomial n (pderiv k b)) +
      poly_eval_via_split_hom (fun k => (c k).fst) (fun k => (t k).fst) θ.fst (Polynomial.derivative P) * θ.snd := by
  have hfst : (fun k => (Sum.elim c t k).fst) = Sum.elim (fun k => (c k).fst) (fun k => (t k).fst) := by
    funext k; cases k <;> rfl
  have hA : ∀ a, (eval_at_derivation c t a).fst = eval_at_derivation (fun k => (c k).fst) (fun k => (t k).fst) a := fun a => by
    rw [eval_at_derivation, coe_eval₂Hom, eval2_triv_sq_zero_ext_fst, hfst]; rfl
  have hB : ∀ a, (eval_at_derivation c t a).snd =
      ∑ k, (Sum.elim c t k).snd * eval_at_derivation (fun k => (c k).fst) (fun k => (t k).fst) (pderiv k a) := fun a => by
    rw [eval_at_derivation, coe_eval₂Hom, eval2_triv_sq_zero_ext_snd, hfst]; rfl
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [poly_eval_via_split_hom, pderiv_sum_additivity_schanuel_height_main, Polynomial.eval₂_add, snd_add, Polynomial.derivative_add] at *
    rw [hp, hq]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  | monomial n a =>
    simp only [poly_eval_via_split_hom, pderiv_monomial_single_x, Polynomial.eval₂_monomial, snd_mul, fst_pow, snd_pow, smul_eq_mul,
      op_smul_eq_mul, hA, hB, Polynomial.derivative_monomial, map_mul, map_natCast, nsmul_eq_mul, Finset.sum_mul,
      Nat.pred_eq_sub_one]
    simp only [mul_assoc]
    ring

private theorem eval_subst_aeval_commute {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : eval_at_derivation (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [eval_at_derivation, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [eval_at_derivation, subst] at hp ⊢ <;> rw [hp]

private theorem snd_via_derivatives {F γ ι : Type} [Field F] [Fintype γ] [Fintype ι] (c : γ → F) (x u : ι → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (eval_at_derivation (algebraMap F (TrivSqZeroExt F F) ∘ c) (fun m => inl (x m) + inr (u m)) P).snd =
      ∑ m, u m * aeval x (pderiv m (subst c P)) := by
  have h : (fun k => (Sum.elim (algebraMap F (TrivSqZeroExt F F) ∘ c) (fun m => inl (x m) + inr (u m)) k).fst) =
      Sum.elim c x := by
    funext k; cases k <;> simp [algebraMap_eq_inl]
  rw [eval_at_derivation, coe_eval₂Hom, eval2_triv_sq_zero_ext_snd, h, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, algebraMap_eq_inl, snd_inl, zero_mul,
    Finset.sum_const_zero, zero_add, snd_add, snd_inr]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← polynomial_eval_vanishing_transfer.subst_commutes_with_pderiv_polynomial_eval_vanishing_transfer, ← eval_subst_aeval_commute]
  simp [eval_at_derivation]

private theorem aeval_pderiv_R {F γ ι : Type} [Field F] (c : γ → F) (y : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ)
    (m : ι) : aeval y (pderiv m (subst c P)) = eval_at_derivation c y (pderiv (.inr m) P) := by
  rw [← polynomial_eval_vanishing_transfer.subst_commutes_with_pderiv_polynomial_eval_vanishing_transfer, ← eval_subst_aeval_commute]
  rfl

theorem existence_implies_formula_instance : existence_implies_formula := by
  intro left_kernel_of_one_minus_eps F _ _ σ _ _ r 𝓛 c₀ x V A γ _ 𝒮 c j ϑ hcj h_extra_24 hreg hypothesis_name hyp i l
  classical
  set t : Fin 𝓛.s → F := fun i => x (.inl (𝓛.e i))
  set z : γ ⊕ Fin 𝓛.s → F := Sum.elim 0 (Pi.single i 1)
  obtain ⟨h_w_nonneg, hW', kernel_nonzero⟩ := hreg
  set δ := -(∑ k, z k * poly_eval_via_split_hom c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b))) /
    poly_eval_via_split_hom c t ϑ (Polynomial.derivative 𝒮.W)
  set cubic_expansion_param : Fin 𝓛.s → TrivSqZeroExt F F := fun k => inl (t k) + inr (Pi.single i 1 k)
  set θ : TrivSqZeroExt F F := inl ϑ + inr δ
  have e1 : (fun k => ((algebraMap F (TrivSqZeroExt F F) ∘ c) k).fst) = c := by
    funext k; simp [algebraMap_eq_inl]
  have e2 : (fun k => (cubic_expansion_param k).fst) = t := by funext k; simp [cubic_expansion_param]
  have g_inverse_lipschitz : θ.fst = ϑ := by simp [θ]
  have hfst : ∀ P, (poly_eval_via_split_hom (algebraMap F _ ∘ c) cubic_expansion_param θ P).fst = poly_eval_via_split_hom c t ϑ P := fun P => by
    rw [fst_decomposition, e1, e2, g_inverse_lipschitz]
  have hsnd : ∀ P, (poly_eval_via_split_hom (algebraMap F _ ∘ c) cubic_expansion_param θ P).snd = 𝒮.sc_bound_coefficient c t ϑ z P := fun P => by
    have eventually_property_c_at_top : ∀ k, (Sum.elim (algebraMap F (TrivSqZeroExt F F) ∘ c) cubic_expansion_param k).snd = z k := by
      rintro (k | k)
      · simp [algebraMap_eq_inl, z]
      · simp only [Sum.elim_inr, cubic_expansion_param, z, snd_add, snd_inl, snd_inr, zero_add]
    rw [snd_decomposition, e1, e2, g_inverse_lipschitz]
    simp only [eventually_property_c_at_top, structure_quotient_projection_lift.sc_bound_coefficient, θ, snd_add, snd_inl, snd_inr, zero_add, δ]
    ring
  have hB0 : poly_eval_via_split_hom c t ϑ 𝒮.B ≠ 0 := fun h => kernel_nonzero l (by simp [structure_quotient_projection_lift.submodule_finite_support_basis, h])
  have h_poly_coeff_nonneg : poly_eval_via_split_hom c t ϑ (𝒮.A l) ≠ 0 := fun h => kernel_nonzero l (by simp [structure_quotient_projection_lift.submodule_finite_support_basis, h])
  have hW : poly_eval_via_split_hom (algebraMap F _ ∘ c) cubic_expansion_param θ 𝒮.W = 0 := by
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [hfst]; exact h_w_nonneg
    · rw [hsnd]; simp only [structure_quotient_projection_lift.sc_bound_coefficient, snd_zero]; field_simp; ring
  have h_bounded_2 : IsUnit (poly_eval_via_split_hom (algebraMap F _ ∘ c) cubic_expansion_param θ 𝒮.B) :=
    isUnit_iff_isUnit_fst.2 (by rw [hfst]; exact hB0.isUnit)
  obtain ⟨h_aeval_eq_zero, h_generic⟩ := hyp _ cubic_expansion_param θ hW h_bounded_2
  set Y : σ ⊕ Fin r → TrivSqZeroExt F F := fun m => poly_eval_via_split_hom (algebraMap F _ ∘ c) cubic_expansion_param θ (𝒮.A m) *
    Ring.inverse (poly_eval_via_split_hom (algebraMap F _ ∘ c) cubic_expansion_param θ 𝒮.B)
  have h_y_b : ∀ m, Y m * poly_eval_via_split_hom (algebraMap F _ ∘ c) cubic_expansion_param θ 𝒮.B = poly_eval_via_split_hom (algebraMap F _ ∘ c) cubic_expansion_param θ (𝒮.A m) :=
    fun m => Ring.inverse_mul_cancel_right _ _ h_bounded_2
  have h_r_bound_le_qy : ∀ m, (Y m).fst = x m := fun m => by
    have h := congrArg TrivSqZeroExt.fst (h_y_b m)
    rw [fst_mul, hfst, hfst] at h
    rw [eq_div_of_mul_eq hB0 h, ← hypothesis_name]
    rfl
  set u : σ ⊕ Fin r → F := fun m => (Y m).snd
  have h_bound_plus_kappa : ∀ m, x m * 𝒮.sc_bound_coefficient c t ϑ z 𝒮.B + u m * poly_eval_via_split_hom c t ϑ 𝒮.B = 𝒮.sc_bound_coefficient c t ϑ z (𝒮.A m) := fun m => by
    have h := congrArg TrivSqZeroExt.snd (h_y_b m)
    rw [snd_mul, smul_eq_mul, op_smul_eq_mul, hfst, hsnd, hsnd, h_r_bound_le_qy] at h
    exact h
  have term_speccz : Y = fun m => inl (x m) + inr (u m) :=
    funext fun m => TrivSqZeroExt.ext (by simp [h_r_bound_le_qy]) (by simp [u])
  have h_mem_filter : ∀ i' ∉ Finset.univ.map (of_card_le_r 𝓛), ∑ m, u m * aeval x (pderiv m (subst c₀ (rho_def 𝓛 i'))) = 0 := by
    intro i' hi'
    have h := (h_aeval_eq_zero i').resolve_right fun ⟨a, ha⟩ => hi' (ha ▸ Finset.mem_map_of_mem _ (Finset.mem_univ a))
    change eval_at_derivation _ Y _ = 0 at h
    rw [term_speccz] at h
    have h2 : eval_at_derivation (algebraMap F (TrivSqZeroExt F F) ∘ c₀) (fun m => inl (x m) + inr (u m)) (rho_def 𝓛 i') = 0 := by
      rw [← h]
      simp only [eval_at_derivation, coe_eval₂Hom, eval₂_rename, Sum.elim_comp_map, ← hcj]
      rfl
    rw [← snd_via_derivatives, h2, snd_zero]
  have h_mem_4 : ∀ i' ∉ Finset.univ.map (of_card_le_r 𝓛), ∑ m, A i m * aeval x (pderiv m (subst c₀ (rho_def 𝓛 i'))) = 0 := by
    rintro (a | k) hi'
    · have ha : a ∉ Finset.univ.map 𝓛.e := fun h => hi' (by simpa [of_card_le_r] using h)
      rw [show rho_def 𝓛 (.inl a) = rename (Sum.map id Sum.inl) (𝓛.R a) from rfl,
        subst_rename_commute.subst_rename_sum_inl_identity, Fintype.sum_sum_type]
      have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst c₀ (𝓛.R a)) : MvPolynomial (σ ⊕ Fin r) F) = 0 :=
        fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
          obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
          exact Sum.inl_ne_inr hb
      simp only [h0, map_zero, mul_zero, Finset.sum_const_zero, add_zero, pderiv_rename Sum.inl_injective,
        aeval_rename, aeval_pderiv_R]
      rw [← (h_extra_24.shift_le_2 i).2 a ha]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp only [show rho_def 𝓛 (.inr k) = 𝓛.ρ k from rfl, aeval_pderiv_R]
      rw [← (h_extra_24.shift_le_2 i).1 k]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hE := (left_kernel_of_one_minus_eps F σ r 𝓛 c₀ x V A h_extra_24).2 (u - A i) (fun m hm => by
      obtain ⟨i', -, rfl⟩ := Finset.mem_map.1 hm
      have h := h_generic i'
      change Y _ = cubic_expansion_param i' at h
      simp only [Pi.sub_apply, u, h, cubic_expansion_param, snd_add, snd_inl, snd_inr, zero_add]
      simp [of_card_le_r, h_extra_24.rational_independence_exponentiation, Pi.single_apply, eq_comm])
    (fun i' hi' => by simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h_mem_filter i' hi', h_mem_4 i' hi', sub_zero])
  have hul : u l = A i l := sub_eq_zero.1 (congrFun hE l)
  have hxl : x l = poly_eval_via_split_hom c t ϑ (𝒮.A l) / poly_eval_via_split_hom c t ϑ 𝒮.B := by rw [← hypothesis_name]; rfl
  have h2 := h_bound_plus_kappa l
  rw [← hul, hxl] at *
  simp only [structure_quotient_projection_lift.partial_derivative_log_ratio]
  field_simp at h2 ⊢
  linear_combination -h2

end bounded_height_framework.diophantine_approximation_bounds.number_field_height.schanuel_height_main
