module
public import Proofs.bivariate_bijection

@[expose] public section

namespace bounded_height_framework.valid_construction.diophantine_approximation_and_lattice_counting

open MvPolynomial bounded_height_framework.valid_construction.hilbert_irreducibility_main

private noncomputable def dual_map_mvpoly (φ : Module.Dual ℚ ℝ) (f : MvPolynomial (Fin 2) ℝ) : lie_adjoint_and_bilinear_forms :=
  ∑ d ∈ f.support, monomial d (φ (f.coeff d))

private theorem dual_map_eval_commutes (φ : Module.Dual ℚ ℝ) (f : MvPolynomial (Fin 2) ℝ)
    (x : Fin 2 → ℚ) : eval x (dual_map_mvpoly φ f) = φ (eval (fun i => (x i : ℝ)) f) := by
  have hp : ∀ d : Fin 2 →₀ ℕ, (d.prod fun i k => (x i : ℝ) ^ k) =
      ((d.prod fun i k => x i ^ k : ℚ) : ℝ) := by
    intro d
    simp [Finsupp.prod]
  conv_rhs => rw [f.as_sum]
  simp only [dual_map_mvpoly, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hp, mul_comm (f.coeff d), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private theorem rat_poly_eval_cast_commute (g : lie_adjoint_and_bilinear_forms) (x : Fin 2 → ℚ) :
    eval (fun i => (x i : ℝ)) (map (algebraMap ℚ ℝ) g) = (eval x g : ℝ) := by
  have h := aeval_algebraMap_apply (B := ℝ) x g
  rw [eval_map, ← aeval_def]
  simpa [Function.comp_def] using h

private theorem cast_fin2_vector (x y : ℕ) :
    (fun i => ((![(x : ℚ), (y : ℚ)] i : ℚ) : ℝ)) = ![(x : ℝ), (y : ℝ)] := by
  funext i
  fin_cases i <;> simp

private theorem mem_region_iff_nonneg_evals {α : ℝ} (hα : 0 < α) (z : ℤ × ℤ) :
    ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_line_region α ↔
      ∃ a b : ℕ, z = ((a : ℤ), (b : ℤ)) ∧ (b : ℝ) ≤ α * a := by
  constructor
  · rintro ⟨h0, h1⟩
    simp only at h0 h1
    have k_nonneg : 0 ≤ z.2 := by exact_mod_cast h0
    have h_coeff_eq_5 : (z.2 : ℝ) ≤ α * z.1 := by exact_mod_cast h1
    have h2 : 0 ≤ z.1 := by
      by_contra hneg
      have : (z.1 : ℝ) < 0 := by exact_mod_cast not_le.mp hneg
      have : (0 : ℝ) ≤ z.2 := by exact_mod_cast k_nonneg
      nlinarith
    refine ⟨z.1.toNat, z.2.toNat, ?_, ?_⟩
    · ext <;> simp [h2, k_nonneg]
    · have e1 : ((z.1.toNat : ℕ) : ℝ) = (z.1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h2
      have e2 : ((z.2.toNat : ℕ) : ℝ) = (z.2 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg k_nonneg
      rw [e1, e2]
      exact h_coeff_eq_5
  · rintro ⟨a, b, rfl, h⟩
    refine ⟨by simp, ?_⟩
    simpa using h

theorem main_theorem_implication : main_theorem_implication_diophantine_approximation_and_lattice_counting := by
  intro hD hA α f hα hf
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  set F := dual_map_mvpoly φ f with h_theta_zero_linear
  have complex_sign_to_zmod2 : ∀ a b : ℕ, (b : ℝ) ≤ α * a →
      (eval ![(a : ℚ), (b : ℚ)] F : ℝ) = eval ![(a : ℝ), (b : ℝ)] f := by
    intro a b hab
    obtain ⟨n, hn⟩ := hf.mapsTo (show ((a, b) : ℕ × ℕ) ∈ {z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1} from hab)
    simp only at hn
    rw [h_theta_zero_linear, dual_map_eval_commutes, cast_fin2_vector, ← hn, ← nsmul_one, map_nsmul, hφ, nsmul_one,
      nsmul_eq_mul, mul_one, Rat.cast_natCast]
  have in_tsch_eval : f = map (algebraMap ℚ ℝ) F := by
    rw [← sub_eq_zero]
    set D := f - map (algebraMap ℚ ℝ) F
    set d := D.totalDegree
    set N := ⌈(d : ℝ) / α⌉₊
    refine eq_zero_of_eval_zero_at_prod_finset D
      ![(Finset.range (d + 1)).image (fun i : ℕ => ((N + i : ℕ) : ℝ)),
        (Finset.range (d + 1)).image (fun j : ℕ => ((j : ℕ) : ℝ))] ?_ ?_
    · intro i
      have hcard : ∀ g : ℕ → ℝ, Function.Injective g → ((Finset.range (d + 1)).image g).card = d + 1 :=
        fun g hg => by rw [Finset.card_image_of_injective _ hg, Finset.card_range]
      fin_cases i
      · have hle := degreeOf_le_totalDegree D 0
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [hcard _ (fun u v h => by simpa using h)]
        omega
      · have hle := degreeOf_le_totalDegree D 1
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hcard _ (fun u v h => by simpa using h)]
        omega
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := Finset.mem_image.mp (hx 0)
      obtain ⟨j, hj, hxj⟩ := Finset.mem_image.mp (hx 1)
      have hx' : x = ![((N + i : ℕ) : ℝ), ((j : ℕ) : ℝ)] := by
        funext k
        fin_cases k
        · simpa using hxi.symm
        · simpa using hxj.symm
      have h_power_eq : (j : ℝ) ≤ α * ((N + i : ℕ) : ℝ) := by
        have hj' : (j : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hN : (d : ℝ) / α ≤ N := Nat.le_ceil _
        have term_kqjcra : (d : ℝ) ≤ α * N := by
          rw [div_le_iff₀ hα] at hN
          linarith
        have : (N : ℝ) ≤ ((N + i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N i
        nlinarith
      have hm := rat_poly_eval_cast_commute F ![((N + i : ℕ) : ℚ), ((j : ℕ) : ℚ)]
      rw [cast_fin2_vector] at hm
      rw [hx', map_sub, hm, complex_sign_to_zmod2 _ _ h_power_eq, sub_self]
  have h_alg_hom : ∀ a b : ℕ, (b : ℝ) ≤ α * a →
      (val F ((a : ℤ), (b : ℤ)) : ℝ) = eval ![(a : ℝ), (b : ℝ)] f := by
    intro a b hab
    rw [← complex_sign_to_zmod2 a b hab]
    simp [val, ev]
  have bijective_decoding_all : val_bij_on_line_region F α := by
    refine ⟨hα, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨a, b, rfl, hab⟩ := (mem_region_iff_nonneg_evals hα z).mp hz
      obtain ⟨n, hn⟩ := hf.mapsTo (show ((a, b) : ℕ × ℕ) ∈ {z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1} from hab)
      refine ⟨n, ?_⟩
      have h := h_alg_hom a b hab
      simp only at hn
      rw [← hn] at h
      exact_mod_cast h.symm
    · intro z hz w hw hzw
      obtain ⟨a, b, rfl, hab⟩ := (mem_region_iff_nonneg_evals hα z).mp hz
      obtain ⟨a', b', rfl, hab'⟩ := (mem_region_iff_nonneg_evals hα w).mp hw
      have h : eval ![(a : ℝ), (b : ℝ)] f = eval ![(a' : ℝ), (b' : ℝ)] f := by
        rw [← h_alg_hom a b hab, ← h_alg_hom a' b' hab', hzw]
      have he := hf.injOn (show ((a, b) : ℕ × ℕ) ∈ {z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1} from hab)
        (show ((a', b') : ℕ × ℕ) ∈ {z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1} from hab') h
      simp only [Prod.mk.injEq] at he
      rw [he.1, he.2]
    · rintro y ⟨n, rfl⟩
      obtain ⟨⟨a, b⟩, hab, hn⟩ := hf.surjOn (Set.mem_range_self n)
      refine ⟨((a : ℤ), (b : ℤ)), (mem_region_iff_nonneg_evals hα _).mpr ⟨a, b, rfl, hab⟩, ?_⟩
      have h := h_alg_hom a b hab
      simp only at hn
      rw [hn] at h
      exact_mod_cast h
  obtain ⟨h2, hq⟩ := hA F α bijective_decoding_all (hD F α bijective_decoding_all)
  refine ⟨?_, hq⟩
  have hm : (map (algebraMap ℚ ℝ) F).totalDegree = F.totalDegree := by
    simp [totalDegree, support_map_of_injective _ (algebraMap ℚ ℝ).injective]
  rw [in_tsch_eval, hm, h2]

end bounded_height_framework.valid_construction.diophantine_approximation_and_lattice_counting
