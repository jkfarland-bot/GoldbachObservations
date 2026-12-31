import LB12SKD.L13a
import LB12SKD.L13b

/-! LB-12. Not for circulation: J.S. decides. SK-D Theorem 3 (j <= 3) and C7 at level 13 (x_1..x_12), all 4096 vectors. -/

namespace LB12SKD

theorem fromChunk (P : ℕ → Prop) (lo : ℕ) (h : ∀ i < 128, P (lo + i)) (m : ℕ) (h1 : lo ≤ m) (h2 : m < lo + 128) : P m := by
  have := h (m - lo) (by omega); rwa [Nat.add_sub_cancel' h1] at this

/-- Theorem 3 (j = 0, 1, 2, 3) and Corollary C7 hold for every vector at level 13. -/
theorem level13 : ∀ m < 4096, T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m) := by
  intro m hm
  by_cases h0 : m < 128
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 0 L13_0 m (by omega) (by omega)
  by_cases h128 : m < 256
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 128 L13_128 m (by omega) (by omega)
  by_cases h256 : m < 384
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 256 L13_256 m (by omega) (by omega)
  by_cases h384 : m < 512
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 384 L13_384 m (by omega) (by omega)
  by_cases h512 : m < 640
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 512 L13_512 m (by omega) (by omega)
  by_cases h640 : m < 768
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 640 L13_640 m (by omega) (by omega)
  by_cases h768 : m < 896
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 768 L13_768 m (by omega) (by omega)
  by_cases h896 : m < 1024
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 896 L13_896 m (by omega) (by omega)
  by_cases h1024 : m < 1152
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 1024 L13_1024 m (by omega) (by omega)
  by_cases h1152 : m < 1280
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 1152 L13_1152 m (by omega) (by omega)
  by_cases h1280 : m < 1408
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 1280 L13_1280 m (by omega) (by omega)
  by_cases h1408 : m < 1536
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 1408 L13_1408 m (by omega) (by omega)
  by_cases h1536 : m < 1664
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 1536 L13_1536 m (by omega) (by omega)
  by_cases h1664 : m < 1792
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 1664 L13_1664 m (by omega) (by omega)
  by_cases h1792 : m < 1920
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 1792 L13_1792 m (by omega) (by omega)
  by_cases h1920 : m < 2048
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 1920 L13_1920 m (by omega) (by omega)
  by_cases h2048 : m < 2176
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 2048 L13_2048 m (by omega) (by omega)
  by_cases h2176 : m < 2304
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 2176 L13_2176 m (by omega) (by omega)
  by_cases h2304 : m < 2432
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 2304 L13_2304 m (by omega) (by omega)
  by_cases h2432 : m < 2560
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 2432 L13_2432 m (by omega) (by omega)
  by_cases h2560 : m < 2688
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 2560 L13_2560 m (by omega) (by omega)
  by_cases h2688 : m < 2816
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 2688 L13_2688 m (by omega) (by omega)
  by_cases h2816 : m < 2944
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 2816 L13_2816 m (by omega) (by omega)
  by_cases h2944 : m < 3072
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 2944 L13_2944 m (by omega) (by omega)
  by_cases h3072 : m < 3200
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 3072 L13_3072 m (by omega) (by omega)
  by_cases h3200 : m < 3328
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 3200 L13_3200 m (by omega) (by omega)
  by_cases h3328 : m < 3456
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 3328 L13_3328 m (by omega) (by omega)
  by_cases h3456 : m < 3584
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 3456 L13_3456 m (by omega) (by omega)
  by_cases h3584 : m < 3712
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 3584 L13_3584 m (by omega) (by omega)
  by_cases h3712 : m < 3840
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 3712 L13_3712 m (by omega) (by omega)
  by_cases h3840 : m < 3968
  · exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 3840 L13_3840 m (by omega) (by omega)
  exact fromChunk (fun m => T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m)) 3968 L13_3968 m (by omega) (by omega)

end LB12SKD

#print axioms LB12SKD.level13
