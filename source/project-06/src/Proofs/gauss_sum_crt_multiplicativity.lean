module

public import Proofs.zmod_gauss_sum
public import Proofs.crt_character_decomp


@[expose] public section

namespace ZMod

private noncomputable def units_zmod_mul_equiv_prod {m n : ℕ} (hmn : m.Coprime n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (chineseRemainder hmn).toMulEquiv).trans MulEquiv.prodUnits

private lemma units_crt_fst_proj {m n : ℕ} (hmn : m.Coprime n) (x : (ZMod (m * n))ˣ) :
    (((units_zmod_mul_equiv_prod hmn x).1 : (ZMod m)ˣ) : ZMod m) =
      castHom (dvd_mul_right m n) (ZMod m) (x : ZMod (m * n)) := by
  simp [units_zmod_mul_equiv_prod, MulEquiv.prodUnits, chineseRemainder, Prod.fst_zmod_cast]

private lemma units_crt_snd_proj {m n : ℕ} (hmn : m.Coprime n) (x : (ZMod (m * n))ˣ) :
    (((units_zmod_mul_equiv_prod hmn x).2 : (ZMod n)ˣ) : ZMod n) =
      castHom (dvd_mul_left n m) (ZMod n) (x : ZMod (m * n)) := by
  simp [units_zmod_mul_equiv_prod, MulEquiv.prodUnits, chineseRemainder, Prod.snd_zmod_cast]

private lemma std_add_char_crt_decomposition_zmod_gauss_sum_2 {m n : ℕ} [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (y : ZMod (m * n)) :
    stdAddChar y =
      stdAddChar (castHom (dvd_mul_right m n) (ZMod m) y * (n : ZMod m)⁻¹) *
        stdAddChar (castHom (dvd_mul_left n m) (ZMod n) y * (m : ZMod n)⁻¹) := by
  have key := std_add_char_crt_decomposition_zmod_gauss_sum_3 hmn (y.val : ℤ)
  simp only [Int.cast_natCast, natCast_zmod_val] at key
  rw [key, castHom_apply, castHom_apply, cast_eq_val, cast_eq_val]

theorem gauss_sum_multiplicativity {m n : ℕ} [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (h k : ℤ) :
    zmod_gauss_sum (m * n) h k =
      zmod_gauss_sum m (h * (n : ZMod m)⁻¹) (k * (n : ZMod m)⁻¹) *
        zmod_gauss_sum n (h * (m : ZMod n)⁻¹) (k * (m : ZMod n)⁻¹) := by
  rw [zmod_gauss_sum, zmod_gauss_sum, zmod_gauss_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (units_zmod_mul_equiv_prod hmn).toEquiv _ _ fun x => ?_
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  rw [std_add_char_crt_decomposition_zmod_gauss_sum_2 hmn, ← Prod.fst_inv, ← Prod.snd_inv, ← map_inv,
    units_crt_fst_proj, units_crt_fst_proj, units_crt_snd_proj,
    units_crt_snd_proj]
  simp only [map_add, map_mul, map_intCast]
  congr 2 <;> ring

end ZMod
