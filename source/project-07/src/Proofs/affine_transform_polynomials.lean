import Proofs.bilinear_avoidance_kernel

noncomputable section
namespace bounded_height_framework.valid_construction.sector_bijection_conjectures
open MvPolynomial bounded_height_framework.valid_construction.hilbert_irreducibility_main bounded_height_framework.valid_construction.diophantine_approximation_and_lattice_counting linear_map_algebra
  linear_transform_avoidance

namespace affine_transform_dual

def dual_map_mvpoly (φ : Module.Dual ℚ ℝ) (f : MvPolynomial (Fin 2) ℝ) : lie_adjoint_and_bilinear_forms :=
  ∑ d ∈ f.support, monomial d (φ (f.coeff d))

theorem dual_map_eval_commutes (φ : Module.Dual ℚ ℝ) (f : MvPolynomial (Fin 2) ℝ)
    (x : Fin 2 → ℚ) : eval x (dual_map_mvpoly φ f) = φ (eval (fun i => (x i : ℝ)) f) := by
  have hp : ∀ d : Fin 2 →₀ ℕ, (d.prod fun i k => (x i : ℝ) ^ k) =
      ((d.prod fun i k => x i ^ k : ℚ) : ℝ) := by
    intro d
    simp [Finsupp.prod]
  conv_rhs => rw [f.as_sum]
  simp only [dual_map_mvpoly, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hp, mul_comm (f.coeff d), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem rat_poly_eval_cast_commute (g : lie_adjoint_and_bilinear_forms) (x : Fin 2 → ℚ) :
    eval (fun i => (x i : ℝ)) (map (algebraMap ℚ ℝ) g) = (eval x g : ℝ) := by
  have h := aeval_algebraMap_apply (B := ℝ) x g
  rw [eval_map, ← aeval_def]
  simpa [Function.comp_def] using h

theorem cast_fin2_vector (z : ℤ × ℤ) :
    (fun i => ((![(z.1 : ℚ), (z.2 : ℚ)] i : ℚ) : ℝ)) = ![(z.1 : ℝ), (z.2 : ℝ)] := by
  funext i
  fin_cases i <;> simp

def affine_transform_polynomials (p : linear_sector_transform) (k : ℕ) : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  linear_2 (((p.a : ℝ) * p.d - p.b * p.c) * p.d) (((p.a : ℝ) * p.d - p.b * p.c) * (p.d * k - p.b))
    (-(((p.a : ℝ) * p.d - p.b * p.c) * p.c)) (((p.a : ℝ) * p.d - p.b * p.c) * (p.a - p.c * k))

theorem affine_transform_eval_nat (p : linear_sector_transform) (k x y : ℕ) :
    (fun i => eval ![(x : ℝ), (y : ℝ)] (affine_transform_polynomials p k i)) =
      ![((transformed_pair p k x y).1 : ℝ), ((transformed_pair p k x y).2 : ℝ)] := by
  funext i
  fin_cases i <;> simp [affine_transform_polynomials, transformed_pair, scaled_inverse_apply] <;> ring

theorem affine_transform_inverse (p : linear_sector_transform) (k : ℕ) (y : Fin 2 → ℝ) :
    (fun i => eval ![((p.a : ℝ) - k * p.c) * y 0 + ((p.b : ℝ) - k * p.d) * y 1,
      (p.c : ℝ) * y 0 + p.d * y 1] (affine_transform_polynomials p k i)) = y := by
  funext i
  fin_cases i <;> simp [affine_transform_polynomials]
  · linear_combination y 0 * det_eq_one_linear_map_algebra (R := ℝ) p
  · linear_combination y 1 * det_eq_one_linear_map_algebra (R := ℝ) p

theorem polynomial_vanishing_on_affine_image (p : linear_sector_transform) (k : ℕ) (D : MvPolynomial (Fin 2) ℝ)
    (hD : ∀ x y : ℕ, eval ![((transformed_pair p k x y).1 : ℝ), ((transformed_pair p k x y).2 : ℝ)] D = 0) : D = 0 := by
  set E := aeval (affine_transform_polynomials p k) D with hE
  have h_e_eq_zero : E = 0 := by
    set d := E.totalDegree
    refine eq_zero_of_eval_zero_at_prod_finset E
      ![(Finset.range (d + 1)).image (fun i : ℕ => (i : ℝ)),
        (Finset.range (d + 1)).image (fun j : ℕ => (j : ℝ))] ?_ ?_
    · intro i
      have hcard : ((Finset.range (d + 1)).image fun i : ℕ => (i : ℝ)).card = d + 1 := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      fin_cases i
      · have hle := degreeOf_le_totalDegree E 0
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        omega
      · have hle := degreeOf_le_totalDegree E 1
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        omega
    · intro x hx
      obtain ⟨i, -, hxi⟩ := Finset.mem_image.mp (hx 0)
      obtain ⟨j, -, hxj⟩ := Finset.mem_image.mp (hx 1)
      have hx' : x = ![(i : ℝ), (j : ℝ)] := by
        funext m
        fin_cases m
        · simpa using hxi.symm
        · simpa using hxj.symm
      rw [hx', hE, eval_aeval_commutes_linear_map_algebra, affine_transform_eval_nat]
      exact hD i j
  refine MvPolynomial.funext fun y => ?_
  rw [map_zero, ← affine_transform_inverse p k y, ← eval_aeval_commutes_linear_map_algebra, ← hE, h_e_eq_zero, map_zero]

end affine_transform_dual

open affine_transform_dual in
theorem conjecture_degree_two_to_result_sector_bijection_conjectures_2 : conjecture_degree_two_to_result_sector_bijection_conjectures_3 := by
  intro h_zero_locus_line rank_bound_inequality s t f hst hf
  have hS := h_zero_locus_line s t hst
  set S : Set (ℚ × ℚ) := {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ polar_sector s t} with h_s_def_3
  have kernel_in_ideal : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ↔ ((z.1 : ℝ), (z.2 : ℝ)) ∈ polar_sector s t := by
    intro z
    simp only [h_s_def_3, Set.mem_ofPred_eq, Rat.cast_intCast]
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  set F := dual_map_mvpoly φ f with h_theta_zero_linear
  have complex_sign_to_zmod2 : ∀ z : ℤ × ℤ, ((z.1 : ℝ), (z.2 : ℝ)) ∈ polar_sector s t →
      (val F z : ℝ) = eval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
    intro z hz
    obtain ⟨n, hn⟩ := hf.mapsTo hz
    simp only at hn
    rw [val, ev, h_theta_zero_linear, dual_map_eval_commutes, cast_fin2_vector, ← hn, ← nsmul_one, map_nsmul, hφ, nsmul_one,
      nsmul_eq_mul, mul_one, Rat.cast_natCast]
  obtain ⟨P, kernel_nonzero, h_weighted_homog_sum⟩ := id hS
  obtain ⟨p, hpP⟩ := List.exists_mem_of_ne_nil P kernel_nonzero
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / p.α)
  have ly_eq_e_yz : 1 ≤ (k : ℝ) * p.α := (div_le_iff₀ p.pos).1 hk
  have in_tsch_eval : f = map (algebraMap ℚ ℝ) F := by
    rw [← sub_eq_zero]
    refine polynomial_vanishing_on_affine_image p k _ fun x y => ?_
    have hz := (kernel_in_ideal _).1 ((h_weighted_homog_sum _).2 ⟨p, hpP, transformed_pair_in_set ly_eq_e_yz x y⟩)
    have hm := rat_poly_eval_cast_commute F ![((transformed_pair p k x y).1 : ℚ), ((transformed_pair p k x y).2 : ℚ)]
    rw [cast_fin2_vector] at hm
    rw [map_sub, hm, ← complex_sign_to_zmod2 _ hz, val, ev, sub_self]
  have bijective_decoding_all : polynomial_bijection_on_set F S := by
    refine ⟨fun z hz => ?_, fun z hz w hw hzw => ?_, ?_⟩
    · obtain ⟨n, hn⟩ := hf.mapsTo ((kernel_in_ideal z).1 hz)
      refine ⟨n, ?_⟩
      have h := complex_sign_to_zmod2 z ((kernel_in_ideal z).1 hz)
      simp only at hn
      rw [← hn] at h
      exact_mod_cast h.symm
    · have h : eval ![(z.1 : ℝ), (z.2 : ℝ)] f = eval ![(w.1 : ℝ), (w.2 : ℝ)] f := by
        rw [← complex_sign_to_zmod2 z ((kernel_in_ideal z).1 hz), ← complex_sign_to_zmod2 w ((kernel_in_ideal w).1 hw), hzw]
      exact hf.injOn ((kernel_in_ideal z).1 hz) ((kernel_in_ideal w).1 hw) h
    · rintro y ⟨n, rfl⟩
      obtain ⟨z, hz, hn⟩ := hf.surjOn (Set.mem_range_self n)
      refine ⟨z, (kernel_in_ideal z).2 hz, ?_⟩
      have h := complex_sign_to_zmod2 z hz
      simp only at hn
      rw [hn] at h
      exact_mod_cast h
  have hm : (map (algebraMap ℚ ℝ) F).totalDegree = F.totalDegree := by
    simp [totalDegree, support_map_of_injective _ (algebraMap ℚ ℝ).injective]
  rw [in_tsch_eval, hm, rank_bound_inequality F S hS bijective_decoding_all]

end bounded_height_framework.valid_construction.sector_bijection_conjectures
