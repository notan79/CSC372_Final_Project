#include <limits.h>

/*@ logic integer V(integer k); */

/*@
  // Preconditions:
  requires n > 0;
  requires \valid(a + (0 .. n-1));
  requires 0 <= k < n;
  requires 0 <= j < n;

  // The initial array matches V
  requires \forall integer i; 0 <= i < n ==> a[i] == V(i);

  // Post-conditions: elements at k and j are swapped
  ensures a[k] == V(j);
  ensures a[j] == V(k);
  
  // All other elements remain unchanged
  ensures \forall integer i; 0 <= i < n && i != k && i != j ==> 
            a[i] == V(i);

  assigns a[k], a[j];
*/
void swap_elements_satisfy(int *a, int n, int k, int j) {
    // 1. Handle aliasing trivial case
    if (k == j) return;

    // 2. Snapshot values into local variables.
    // This decouples the math from the array pointers, preventing the
    // prover from "forgetting" the value of a[k] when a[j] is updated.
    int val_k = a[k];
    int val_j = a[j];

    // 3. Perform the arithmetic swap on the local variables
    //    val_k = val_k + val_j
    val_k = (int)((unsigned int)val_k + (unsigned int)val_j);

    //    val_j = val_k - val_j  (Now val_j holds original val_k)
    val_j = (int)((unsigned int)val_k - (unsigned int)val_j);

    //    val_k = val_k - val_j  (Now val_k holds original val_j)
    val_k = (int)((unsigned int)val_k - (unsigned int)val_j);

    // 4. Write the results back to the array
    a[k] = val_k;
    a[j] = val_j;
}


/*@
  // Preconditions:
  requires n > 0;
  requires \valid(a + (0 .. n-1));
  requires 0 <= k < n;
  requires 0 <= j < n;

  // The initial array matches V
  requires \forall integer i; 0 <= i < n ==> a[i] == V(i);

  // Post-conditions: elements at k and j are swapped
  ensures a[k] == V(j);
  ensures a[j] == V(k);
  
  // All other elements remain unchanged
  ensures \forall integer i; 0 <= i < n && i != k && i != j ==> 
            a[i] == V(i);

  assigns a[k], a[j];
*/
void swap_elements_falsify(int *a, int n, int k, int j) {
    // 1. Add both values and store in a[k]
    a[k] = a[k] + a[j]; 
    
    // 2. Subtract the new a[k] by a[j] to get the original value of a[k], storing it in a[j]
    a[j] = a[k] - a[j]; 
    
    // 3. Subtract the new a[k] by the new a[j] to get the original value of a[j], storing it in a[k]
    a[k] = a[k] - a[j];
}